/*
 * mockingbird: a tiny untyped lambda calculus and SKI combinator machine.
 *
 * Self-contained, single-file, no dependencies beyond libc.
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define MOCKINGBIRD_VERSION "1.0.0"
#define DEFAULT_STEP_LIMIT 100000L

/* ------------------------------------------------------------------ */
/* options                                                             */
/* ------------------------------------------------------------------ */

typedef struct {
    int applicative;
    int ski;
    int trace;
    long limit;
    int color;
} Options;

static const char *col(const Options *o, const char *code) {
    return o->color ? code : "";
}

#define C_RESET "\x1b[0m"
#define C_BOLD "\x1b[1m"
#define C_DIM "\x1b[2m"
#define C_RED "\x1b[1;31m"
#define C_GREEN "\x1b[1;32m"
#define C_BLUE "\x1b[1;34m"
#define C_CYAN "\x1b[1;36m"

/* ------------------------------------------------------------------ */
/* arena                                                               */
/* ------------------------------------------------------------------ */

typedef struct Chunk {
    struct Chunk *next;
    size_t used, cap;
    unsigned char *data;
} Chunk;

typedef struct {
    Chunk *head;
} Arena;

static void die(const char *msg) {
    fprintf(stderr, "mockingbird: %s\n", msg);
    exit(1);
}

static void *arena_alloc(Arena *a, size_t n) {
    n = (n + 15u) & ~(size_t)15u;
    if (n == 0) n = 16;
    if (!a->head || a->head->used + n > a->head->cap) {
        size_t cap = n > 4096 ? n : 4096;
        Chunk *c = malloc(sizeof *c);
        if (!c) die("out of memory");
        c->data = malloc(cap);
        if (!c->data) die("out of memory");
        c->used = 0;
        c->cap = cap;
        c->next = a->head;
        a->head = c;
    }
    void *p = a->head->data + a->head->used;
    a->head->used += n;
    return p;
}

static char *arena_strndup(Arena *a, const char *s, size_t n) {
    char *p = arena_alloc(a, n + 1);
    memcpy(p, s, n);
    p[n] = '\0';
    return p;
}

static char *arena_strdup(Arena *a, const char *s) {
    return arena_strndup(a, s, strlen(s));
}

static void arena_reset(Arena *a) {
    Chunk *c = a->head;
    while (c) {
        Chunk *next = c->next;
        free(c->data);
        free(c);
        c = next;
    }
    a->head = NULL;
}

static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = malloc(n);
    if (!p) die("out of memory");
    memcpy(p, s, n);
    return p;
}

/* ------------------------------------------------------------------ */
/* terms                                                               */
/* ------------------------------------------------------------------ */

typedef enum { T_VAR, T_LAM, T_APP } TermKind;

typedef struct Term Term;
struct Term {
    TermKind kind;
    const char *name;      /* variable name or lambda binder */
    const Term *left;      /* lambda body or application function */
    const Term *right;     /* application argument */
};

static Term *mk_var(Arena *a, const char *name) {
    Term *t = arena_alloc(a, sizeof *t);
    t->kind = T_VAR;
    t->name = arena_strdup(a, name);
    t->left = NULL;
    t->right = NULL;
    return t;
}

static Term *mk_lam(Arena *a, const char *name, const Term *body) {
    Term *t = arena_alloc(a, sizeof *t);
    t->kind = T_LAM;
    t->name = arena_strdup(a, name);
    t->left = body;
    t->right = NULL;
    return t;
}

static Term *mk_app(Arena *a, const Term *fn, const Term *arg) {
    Term *t = arena_alloc(a, sizeof *t);
    t->kind = T_APP;
    t->name = NULL;
    t->left = fn;
    t->right = arg;
    return t;
}

static int is_free(const Term *t, const char *name) {
    switch (t->kind) {
    case T_VAR:
        return strcmp(t->name, name) == 0;
    case T_APP:
        return is_free(t->left, name) || is_free(t->right, name);
    case T_LAM:
        return strcmp(t->name, name) != 0 && is_free(t->left, name);
    }
    return 0;
}

static int name_occurs(const Term *t, const char *name) {
    switch (t->kind) {
    case T_VAR:
        return strcmp(t->name, name) == 0;
    case T_LAM:
        return strcmp(t->name, name) == 0 || name_occurs(t->left, name);
    case T_APP:
        return name_occurs(t->left, name) || name_occurs(t->right, name);
    }
    return 0;
}

static int fresh_counter = 0;

static const char *fresh_name(Arena *a, const char *base, const Term *t1, const Term *t2) {
    char buf[64];
    for (;;) {
        snprintf(buf, sizeof buf, "%.48s%d", base, ++fresh_counter);
        if (!name_occurs(t1, buf) && !name_occurs(t2, buf)) {
            return arena_strdup(a, buf);
        }
    }
}

/* ------------------------------------------------------------------ */
/* printing                                                            */
/* ------------------------------------------------------------------ */

enum { PREC_LAM = 1, PREC_APP = 2, PREC_ATOM = 3 };

static int term_prec(const Term *t) {
    if (t->kind == T_LAM) return PREC_LAM;
    if (t->kind == T_APP) return PREC_APP;
    return PREC_ATOM;
}

static void print_rec(FILE *out, const Term *t, int context) {
    int parens = term_prec(t) < context;
    if (parens) fputc('(', out);
    switch (t->kind) {
    case T_VAR:
        fputs(t->name, out);
        break;
    case T_LAM:
        fputs("λ", out);
        fputs(t->name, out);
        fputs(". ", out);
        print_rec(out, t->left, PREC_LAM);
        break;
    case T_APP:
        print_rec(out, t->left, PREC_APP);
        fputc(' ', out);
        print_rec(out, t->right, PREC_ATOM);
        break;
    }
    if (parens) fputc(')', out);
}

static void print_term(FILE *out, const Term *t) {
    print_rec(out, t, PREC_LAM);
}

/* ------------------------------------------------------------------ */
/* parser                                                              */
/* ------------------------------------------------------------------ */

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
    Arena *arena;
    int failed;
    char err[128];
    size_t err_pos;
} Parser;

static void parser_fail(Parser *p, const char *msg) {
    if (!p->failed) {
        p->failed = 1;
        snprintf(p->err, sizeof p->err, "%s", msg);
        p->err_pos = p->pos;
    }
}

static void skip_ws(Parser *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') p->pos++;
        else break;
    }
}

static int is_ident_start(unsigned char c) {
    return isalpha(c) || c == '_';
}

static int is_ident_char(unsigned char c) {
    return isalnum(c) || c == '_' || c == '\'';
}

static int at_lambda(const Parser *p) {
    if (p->pos >= p->len) return 0;
    if (p->src[p->pos] == '\\') return 1;
    return (unsigned char)p->src[p->pos] == 0xCE &&
           p->pos + 1 < p->len &&
           (unsigned char)p->src[p->pos + 1] == 0xBB;
}

static const Term *parse_term(Parser *p);

static const Term *parse_atom(Parser *p) {
    skip_ws(p);
    if (p->pos >= p->len) {
        parser_fail(p, "unexpected end of input");
        return NULL;
    }
    char c = p->src[p->pos];
    if (c == '(') {
        p->pos++;
        const Term *t = parse_term(p);
        if (!t) return NULL;
        skip_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ')') {
            parser_fail(p, "expected ')'");
            return NULL;
        }
        p->pos++;
        return t;
    }
    if (is_ident_start((unsigned char)c)) {
        size_t start = p->pos++;
        while (p->pos < p->len && is_ident_char((unsigned char)p->src[p->pos])) p->pos++;
        char *name = arena_strndup(p->arena, p->src + start, p->pos - start);
        return mk_var(p->arena, name);
    }
    if (c == ')') parser_fail(p, "unexpected ')'");
    else if (c == '.') parser_fail(p, "unexpected '.'");
    else parser_fail(p, "expected variable or '('");
    return NULL;
}

static const Term *parse_app(Parser *p) {
    const Term *t = parse_atom(p);
    if (!t) return NULL;
    for (;;) {
        skip_ws(p);
        if (p->pos >= p->len) break;
        char c = p->src[p->pos];
        if (c == '(' || is_ident_start((unsigned char)c)) {
            const Term *arg = parse_atom(p);
            if (!arg) return NULL;
            t = mk_app(p->arena, t, arg);
        } else if (at_lambda(p)) {
            parser_fail(p, "a lambda used as an argument needs parentheses");
            return NULL;
        } else {
            break;
        }
    }
    return t;
}

static const Term *parse_term(Parser *p) {
    skip_ws(p);
    if (at_lambda(p)) {
        p->pos += (p->src[p->pos] == '\\') ? 1 : 2;
        const char *binders[32];
        size_t count = 0;
        for (;;) {
            skip_ws(p);
            if (p->pos >= p->len) {
                parser_fail(p, "unexpected end of input in lambda");
                return NULL;
            }
            if (p->src[p->pos] == '.') break;
            if (!is_ident_start((unsigned char)p->src[p->pos])) {
                parser_fail(p, count ? "expected '.' after lambda binders"
                                     : "expected variable after lambda");
                return NULL;
            }
            if (count == 32) {
                parser_fail(p, "too many lambda binders");
                return NULL;
            }
            size_t start = p->pos++;
            while (p->pos < p->len && is_ident_char((unsigned char)p->src[p->pos])) p->pos++;
            binders[count++] = arena_strndup(p->arena, p->src + start, p->pos - start);
        }
        if (count == 0) {
            parser_fail(p, "expected variable after lambda");
            return NULL;
        }
        p->pos++; /* '.' */
        const Term *body = parse_term(p);
        if (!body) return NULL;
        for (size_t i = count; i-- > 0;) body = mk_lam(p->arena, binders[i], body);
        return body;
    }
    return parse_app(p);
}

static const Term *parse_text(Arena *a, const char *src, char *err, size_t errsz, size_t *errpos) {
    Parser p;
    memset(&p, 0, sizeof p);
    p.src = src;
    p.len = strlen(src);
    p.arena = a;
    const Term *t = parse_term(&p);
    if (t) {
        skip_ws(&p);
        if (p.pos < p.len) parser_fail(&p, "unexpected input");
    }
    if (p.failed || !t) {
        if (err) snprintf(err, errsz, "%s", p.err[0] ? p.err : "parse error");
        if (errpos) *errpos = p.err_pos;
        return NULL;
    }
    return t;
}

static void report_parse_error(const char *src, const char *msg, size_t pos) {
    fprintf(stderr, "parse error: %s\n", msg);
    fprintf(stderr, "  %s\n", src);
    size_t len = strlen(src);
    if (pos > len) pos = len;
    size_t col = 0;
    for (size_t i = 0; i < pos; i++) col += (src[i] == '\t') ? 4 : 1;
    fputs("  ", stderr);
    for (size_t i = 0; i < col; i++) fputc(' ', stderr);
    fputs("^\n", stderr);
}

/* ------------------------------------------------------------------ */
/* beta reduction                                                      */
/* ------------------------------------------------------------------ */

static const Term *subst(Arena *a, const Term *t, const char *var, const Term *repl) {
    switch (t->kind) {
    case T_VAR:
        return strcmp(t->name, var) == 0 ? repl : t;
    case T_APP: {
        const Term *l = subst(a, t->left, var, repl);
        const Term *r = subst(a, t->right, var, repl);
        if (l == t->left && r == t->right) return t;
        return mk_app(a, l, r);
    }
    case T_LAM: {
        if (strcmp(t->name, var) == 0) return t;
        if (is_free(repl, t->name)) {
            const char *nv = fresh_name(a, t->name, t->left, repl);
            const Term *renamed = subst(a, t->left, t->name, mk_var(a, nv));
            const Term *body = subst(a, renamed, var, repl);
            return mk_lam(a, nv, body);
        }
        const Term *body = subst(a, t->left, var, repl);
        if (body == t->left) return t;
        return mk_lam(a, t->name, body);
    }
    }
    return t;
}

/* Leftmost-outermost, including under binders. */
static int step_normal(Arena *a, const Term **tp) {
    const Term *t = *tp;
    if (t->kind == T_LAM) {
        const Term *body = t->left;
        if (step_normal(a, &body)) {
            *tp = mk_lam(a, t->name, body);
            return 1;
        }
        return 0;
    }
    if (t->kind == T_APP) {
        if (t->left->kind == T_LAM) {
            *tp = subst(a, t->left->left, t->left->name, t->right);
            return 1;
        }
        const Term *l = t->left;
        if (step_normal(a, &l)) {
            *tp = mk_app(a, l, t->right);
            return 1;
        }
        const Term *r = t->right;
        if (step_normal(a, &r)) {
            *tp = mk_app(a, t->left, r);
            return 1;
        }
    }
    return 0;
}

/* Leftmost-innermost: arguments must be in normal form first. */
static int step_applicative(Arena *a, const Term **tp) {
    const Term *t = *tp;
    if (t->kind == T_LAM) {
        const Term *body = t->left;
        if (step_applicative(a, &body)) {
            *tp = mk_lam(a, t->name, body);
            return 1;
        }
        return 0;
    }
    if (t->kind == T_APP) {
        const Term *l = t->left;
        if (step_applicative(a, &l)) {
            *tp = mk_app(a, l, t->right);
            return 1;
        }
        const Term *r = t->right;
        if (step_applicative(a, &r)) {
            *tp = mk_app(a, t->left, r);
            return 1;
        }
        if (t->left->kind == T_LAM) {
            *tp = subst(a, t->left->left, t->left->name, t->right);
            return 1;
        }
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* bracket abstraction: lambda terms -> S, K, I                        */
/* ------------------------------------------------------------------ */

static const Term *compile_ski(Arena *a, const Term *t);

static const Term *abstract_var(Arena *a, const char *x, const Term *t) {
    if (t->kind == T_APP) {
        /* eta: [x](M x) = M when x is not free in M */
        if (t->right->kind == T_VAR && strcmp(t->right->name, x) == 0 &&
            !is_free(t->left, x)) {
            return t->left;
        }
        const Term *l = abstract_var(a, x, t->left);
        const Term *r = abstract_var(a, x, t->right);
        return mk_app(a, mk_app(a, mk_var(a, "S"), l), r);
    }
    if (t->kind == T_VAR) {
        if (strcmp(t->name, x) == 0) return mk_var(a, "I");
        return mk_app(a, mk_var(a, "K"), t);
    }
    return t;
}

static const Term *compile_ski(Arena *a, const Term *t) {
    switch (t->kind) {
    case T_VAR:
        return t;
    case T_APP:
        return mk_app(a, compile_ski(a, t->left), compile_ski(a, t->right));
    case T_LAM: {
        const Term *body = compile_ski(a, t->left);
        return abstract_var(a, t->name, body);
    }
    }
    return t;
}

/* ------------------------------------------------------------------ */
/* SKI reduction                                                       */
/* ------------------------------------------------------------------ */

static const Term *apply_many(Arena *a, const Term *head, const Term **args,
                              size_t from, size_t n) {
    const Term *res = head;
    for (size_t i = from; i < n; i++) res = mk_app(a, res, args[i]);
    return res;
}

/* Leftmost-outermost combinatory reduction: S x y z -> x z (y z), K x y -> x, I x -> x. */
static int step_ski(Arena *a, const Term **tp) {
    const Term *t = *tp;
    if (t->kind != T_APP) return 0;

    size_t cap = 8, n = 0;
    const Term **args = malloc(cap * sizeof *args);
    if (!args) die("out of memory");
    const Term *h = t;
    while (h->kind == T_APP) {
        if (n == cap) {
            cap *= 2;
            const Term **na = realloc(args, cap * sizeof *args);
            if (!na) die("out of memory");
            args = na;
        }
        args[n++] = h->right;
        h = h->left;
    }
    for (size_t i = 0; i < n / 2; i++) {
        const Term *tmp = args[i];
        args[i] = args[n - 1 - i];
        args[n - 1 - i] = tmp;
    }

    int reduced = 0;
    const char *hn = (h->kind == T_VAR) ? h->name : NULL;

    if (hn && strcmp(hn, "I") == 0 && n >= 1) {
        *tp = apply_many(a, args[0], args, 1, n);
        reduced = 1;
    } else if (hn && strcmp(hn, "K") == 0 && n >= 2) {
        const Term *res = args[0];
        for (size_t i = 2; i < n; i++) res = mk_app(a, res, args[i]);
        *tp = res;
        reduced = 1;
    } else if (hn && strcmp(hn, "S") == 0 && n >= 3) {
        const Term *x = args[0];
        const Term *y = args[1];
        const Term *z = args[2];
        const Term *res = mk_app(a, mk_app(a, x, z), mk_app(a, y, z));
        for (size_t i = 3; i < n; i++) res = mk_app(a, res, args[i]);
        *tp = res;
        reduced = 1;
    } else {
        for (size_t i = 0; i < n; i++) {
            const Term *arg = args[i];
            if (step_ski(a, &arg)) {
                const Term *res = apply_many(a, h, args, 0, i);
                res = mk_app(a, res, arg);
                res = apply_many(a, res, args, i + 1, n);
                *tp = res;
                reduced = 1;
                break;
            }
        }
    }

    free(args);
    return reduced;
}

/* ------------------------------------------------------------------ */
/* normalization driver                                                */
/* ------------------------------------------------------------------ */

static void print_trace_line(long step, const Term *t) {
    printf("  %ld: ", step);
    print_term(stdout, t);
    putchar('\n');
}

static void normalize(Arena *a, const Term **work, int ski, int applicative,
                      long limit, int trace, long *steps_out, int *limit_hit) {
    long steps = 0;
    int hit = 0;
    if (trace) print_trace_line(0, *work);
    for (;;) {
        int changed = ski ? step_ski(a, work)
                          : (applicative ? step_applicative(a, work)
                                         : step_normal(a, work));
        if (!changed) break;
        steps++;
        if (trace) print_trace_line(steps, *work);
        if (steps >= limit) {
            /* Make sure we are not merely stopping on an exact normal form. */
            const Term *probe = *work;
            int more = ski ? step_ski(a, &probe)
                           : (applicative ? step_applicative(a, &probe)
                                          : step_normal(a, &probe));
            if (more) hit = 1;
            break;
        }
    }
    *steps_out = steps;
    *limit_hit = hit;
}

/* Recognize Church numerals: λf. λx. f (f ... x). */
static int church_count(const Term *t, const char *f, const char *x) {
    if (t->kind == T_VAR) {
        return strcmp(t->name, x) == 0 ? 0 : -1;
    }
    if (t->kind == T_APP && t->left->kind == T_VAR &&
        strcmp(t->left->name, f) == 0) {
        int c = church_count(t->right, f, x);
        return c < 0 ? -1 : c + 1;
    }
    return -1;
}

static int church_value(const Term *t) {
    if (t->kind == T_LAM && t->left->kind == T_LAM) {
        return church_count(t->left->left, t->name, t->left->name);
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* definitions and macro expansion                                     */
/* ------------------------------------------------------------------ */

typedef struct {
    char *name;
    char *src;
} Def;

typedef struct {
    Def *items;
    size_t len, cap;
} Env;

typedef struct Binding {
    const char *name;
    const struct Binding *next;
} Binding;

static void env_set(Env *env, const char *name, const char *src) {
    for (size_t i = 0; i < env->len; i++) {
        if (strcmp(env->items[i].name, name) == 0) {
            free(env->items[i].src);
            env->items[i].src = xstrdup(src);
            return;
        }
    }
    if (env->len == env->cap) {
        size_t cap = env->cap ? env->cap * 2 : 16;
        Def *items = realloc(env->items, cap * sizeof *items);
        if (!items) die("out of memory");
        env->items = items;
        env->cap = cap;
    }
    env->items[env->len].name = xstrdup(name);
    env->items[env->len].src = xstrdup(src);
    env->len++;
}

static const Def *env_find(const Env *env, const char *name) {
    for (size_t i = 0; i < env->len; i++) {
        if (strcmp(env->items[i].name, name) == 0) return &env->items[i];
    }
    return NULL;
}

static void env_free(Env *env) {
    for (size_t i = 0; i < env->len; i++) {
        free(env->items[i].name);
        free(env->items[i].src);
    }
    free(env->items);
    env->items = NULL;
    env->len = env->cap = 0;
}

static const Term *expand_term(Arena *a, const Term *t, const Env *env,
                               const Binding *bound, int depth,
                               char *err, size_t errsz) {
    if (depth > 200) {
        snprintf(err, errsz, "definition expansion is too deep");
        return NULL;
    }
    switch (t->kind) {
    case T_VAR: {
        for (const Binding *b = bound; b; b = b->next) {
            if (strcmp(b->name, t->name) == 0) return t;
        }
        const Def *d = env_find(env, t->name);
        if (!d) return t;
        char perr[128];
        size_t ppos = 0;
        const Term *rhs = parse_text(a, d->src, perr, sizeof perr, &ppos);
        if (!rhs) {
            snprintf(err, errsz, "definition of '%s': %s", d->name, perr);
            return NULL;
        }
        return expand_term(a, rhs, env, NULL, depth + 1, err, errsz);
    }
    case T_LAM: {
        Binding nb;
        nb.name = t->name;
        nb.next = bound;
        const Term *body = expand_term(a, t->left, env, &nb, depth, err, errsz);
        if (!body) return NULL;
        if (body == t->left) return t;
        return mk_lam(a, t->name, body);
    }
    case T_APP: {
        const Term *l = expand_term(a, t->left, env, bound, depth, err, errsz);
        if (!l) return NULL;
        const Term *r = expand_term(a, t->right, env, bound, depth, err, errsz);
        if (!r) return NULL;
        if (l == t->left && r == t->right) return t;
        return mk_app(a, l, r);
    }
    }
    return t;
}

/* ------------------------------------------------------------------ */
/* evaluation                                                          */
/* ------------------------------------------------------------------ */

static void print_annotation(const Options *opt, const char *fmt, ...) {
    char buf[256];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(buf, sizeof buf, fmt, ap);
    va_end(ap);
    printf("  %s[%s]%s\n", col(opt, C_DIM), buf, col(opt, C_RESET));
}

static int evaluate_text(Arena *a, const Env *env, const char *text, const Options *opt) {
    fresh_counter = 0;

    char perr[128];
    size_t epos = 0;
    const Term *t = parse_text(a, text, perr, sizeof perr, &epos);
    if (!t) {
        report_parse_error(text, perr, epos);
        return 1;
    }

    char xerr[160];
    const Term *expanded = expand_term(a, t, env, NULL, 0, xerr, sizeof xerr);
    if (!expanded) {
        fprintf(stderr, "%serror:%s %s\n", col(opt, C_RED), col(opt, C_RESET), xerr);
        return 1;
    }

    const Term *work = expanded;
    if (opt->ski) {
        work = compile_ski(a, expanded);
        printf("%sSKI:%s ", col(opt, C_BLUE), col(opt, C_RESET));
        print_term(stdout, work);
        putchar('\n');
    }

    long steps = 0;
    int limit_hit = 0;
    normalize(a, &work, opt->ski, opt->applicative, opt->limit, opt->trace,
              &steps, &limit_hit);

    printf("%s=>%s ", col(opt, C_GREEN), col(opt, C_RESET));
    print_term(stdout, work);
    putchar('\n');

    if (limit_hit) {
        print_annotation(opt, "stopped after %ld step%s", steps,
                         steps == 1 ? "" : "s");
        return 2;
    }

    if (!opt->ski) {
        int cv = church_value(work);
        if (cv >= 0) {
            print_annotation(opt, "Church %d, %ld step%s", cv, steps,
                             steps == 1 ? "" : "s");
        } else if (steps == 0) {
            print_annotation(opt, "normal form");
        } else {
            print_annotation(opt, "%ld step%s", steps, steps == 1 ? "" : "s");
        }
    } else {
        if (steps == 0) print_annotation(opt, "normal form");
        else print_annotation(opt, "%ld step%s", steps, steps == 1 ? "" : "s");
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* demos                                                               */
/* ------------------------------------------------------------------ */

static const char *const demo_church[] = {
    ":def zero = \\f x. x",
    ":def one = \\f x. f x",
    ":def two = \\f x. f (f x)",
    ":def three = \\f x. f (f (f x))",
    ":def four = \\f x. f (f (f (f x)))",
    ":def true = \\x y. x",
    ":def false = \\x y. y",
    ":def succ = \\n f x. f (n f x)",
    ":def add = \\m n f x. m f (n f x)",
    ":def mul = \\m n f. m (n f)",
    ":def pow = \\b e. e b",
    ":def pred = \\n f x. n (\\g h. h (g f)) (\\u. x) (\\u. u)",
    ":def iszero = \\n. n (\\x. false) true",
    ":def Y = \\f. (\\x. f (x x)) (\\x. f (x x))",
    ":def fact = Y (\\f n. iszero n one (mul n (f (pred n))))",
    "succ two",
    "add two three",
    "mul two three",
    "pow two three",
    "pred four",
    "iszero zero",
    "iszero three",
    "fact three",
    NULL
};

static const char *const demo_logic[] = {
    ":def true = \\x y. x",
    ":def false = \\x y. y",
    ":def not = \\p. p false true",
    ":def and = \\p q. p q false",
    ":def or = \\p q. p true q",
    ":def pair = \\a b f. f a b",
    ":def fst = \\p. p true",
    ":def snd = \\p. p false",
    "not true",
    "not false",
    "and true false",
    "or false true",
    "fst (pair a b)",
    "snd (pair a b)",
    NULL
};

static const char *const demo_divergence[] = {
    ":def omega = (\\x. x x) (\\x. x x)",
    ":def const = \\x y. y",
    "const omega",
    ":limit 1000",
    ":app const omega",
    NULL
};

static const char *const demo_ski[] = {
    ":limit 10000",
    ":ski \\x. x",
    ":ski \\x y. x",
    ":ski \\x y. y",
    ":ski \\x. x x",
    ":ski (\\x. x) y",
    ":ski (\\x y. x) a b",
    NULL
};

typedef struct {
    const char *name;
    const char *about;
    const char *const *lines;
} Demo;

static const Demo demos[] = {
    { "church",     "Church numerals and arithmetic",   demo_church },
    { "logic",      "booleans and pairs",                demo_logic },
    { "divergence", "normal order vs applicative order", demo_divergence },
    { "ski",        "bracket abstraction to S, K, I",    demo_ski },
};

#define NDEMOS (sizeof demos / sizeof demos[0])

static void list_demos(void) {
    puts("available demos:");
    for (size_t i = 0; i < NDEMOS; i++) {
        printf("  %-11s  %s\n", demos[i].name, demos[i].about);
    }
}

static int run_demo(const char *name, Env *env, Options *opts);

/* ------------------------------------------------------------------ */
/* command processing                                                  */
/* ------------------------------------------------------------------ */

static int process_line(char *line, Env *env, Options *opts) {
    char *s = line;
    while (*s && isspace((unsigned char)*s)) s++;
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) s[--len] = '\0';
    if (len == 0) return 0;

    if (s[0] != ':') {
        Arena a = {0};
        evaluate_text(&a, env, s, opts);
        arena_reset(&a);
        return 0;
    }

    char *cmd = s + 1;
    char *p = cmd;
    while (*p && !isspace((unsigned char)*p)) p++;
    if (*p) {
        *p = '\0';
        p++;
    }
    while (*p && isspace((unsigned char)*p)) p++;
    char *rest = p;

    if (strcmp(cmd, "help") == 0 || strcmp(cmd, "h") == 0) {
        puts("  TERM                 normalize a lambda term (normal order)");
        puts("  :app TERM            normalize using applicative order");
        puts("  :ski TERM            compile to S, K, I combinators and normalize");
        puts("  :trace TERM          print every reduction step");
        puts("  :def NAME = TERM     define a macro");
        puts("  :defs                list defined macros");
        puts("  :limit [N]           show or set the step limit");
        puts("  :demo [NAME]         list or run a demo");
        puts("  :help, :quit         this help, leave");
        return 0;
    }
    if (strcmp(cmd, "quit") == 0 || strcmp(cmd, "q") == 0) return -1;

    if (strcmp(cmd, "def") == 0) {
        if (!is_ident_start((unsigned char)*rest)) {
            fprintf(stderr, "usage: :def NAME = TERM\n");
            return 0;
        }
        char name[64];
        size_t nl = 0;
        while (is_ident_char((unsigned char)*rest) && nl + 1 < sizeof name) {
            name[nl++] = *rest++;
        }
        name[nl] = '\0';
        while (*rest && isspace((unsigned char)*rest)) rest++;
        if (*rest == '=') {
            rest++;
            while (*rest && isspace((unsigned char)*rest)) rest++;
        }
        if (!*rest) {
            fprintf(stderr, "usage: :def NAME = TERM\n");
            return 0;
        }
        Arena a = {0};
        char perr[128];
        size_t epos = 0;
        const Term *t = parse_text(&a, rest, perr, sizeof perr, &epos);
        if (!t) {
            report_parse_error(rest, perr, epos);
            arena_reset(&a);
            return 0;
        }
        printf("%s = ", name);
        print_term(stdout, t);
        putchar('\n');
        env_set(env, name, rest);
        arena_reset(&a);
        return 0;
    }

    if (strcmp(cmd, "defs") == 0) {
        if (env->len == 0) {
            puts("no definitions");
            return 0;
        }
        for (size_t i = 0; i < env->len; i++) {
            printf("%s = %s\n", env->items[i].name, env->items[i].src);
        }
        return 0;
    }

    if (strcmp(cmd, "limit") == 0) {
        if (!*rest) {
            printf("step limit = %ld\n", opts->limit);
            return 0;
        }
        char *end = NULL;
        errno = 0;
        long v = strtol(rest, &end, 10);
        while (end && *end && isspace((unsigned char)*end)) end++;
        if (errno || !end || *end || v <= 0) {
            fprintf(stderr, "usage: :limit N   (N must be a positive integer)\n");
            return 0;
        }
        opts->limit = v;
        printf("step limit = %ld\n", v);
        return 0;
    }

    if (strcmp(cmd, "demo") == 0) {
        if (!*rest) {
            list_demos();
        } else {
            run_demo(rest, env, opts);
        }
        return 0;
    }

    if (strcmp(cmd, "app") == 0 || strcmp(cmd, "ski") == 0 || strcmp(cmd, "trace") == 0) {
        if (!*rest) {
            fprintf(stderr, "error: :%s needs a term\n", cmd);
            return 0;
        }
        Options o = *opts;
        if (strcmp(cmd, "app") == 0) {
            o.applicative = 1;
            o.ski = 0;
            o.trace = 0;
        } else if (strcmp(cmd, "ski") == 0) {
            o.ski = 1;
            o.trace = 0;
        } else {
            o.trace = 1;
            o.ski = 0;
        }
        Arena a = {0};
        evaluate_text(&a, env, rest, &o);
        arena_reset(&a);
        return 0;
    }

    fprintf(stderr, "unknown command ':%s' (try :help)\n", cmd);
    return 0;
}

static int run_demo(const char *name, Env *env, Options *opts) {
    const Demo *d = NULL;
    for (size_t i = 0; i < NDEMOS; i++) {
        if (strcmp(demos[i].name, name) == 0) {
            d = &demos[i];
            break;
        }
    }
    if (!d) {
        fprintf(stderr, "unknown demo '%s' (try :demo)\n", name);
        return 1;
    }
    Options saved = *opts;
    for (const char *const *l = d->lines; *l; l++) {
        char *copy = xstrdup(*l);
        printf("%sλ>%s %s\n", col(opts, C_CYAN), col(opts, C_RESET), *l);
        process_line(copy, env, opts);
        free(copy);
    }
    *opts = saved;
    return 0;
}

/* ------------------------------------------------------------------ */
/* REPL and CLI                                                        */
/* ------------------------------------------------------------------ */

static void print_usage(FILE *out) {
    fputs("usage: mockingbird [options] [term]\n"
          "\n"
          "options:\n"
          "  -e, --eval TERM      evaluate TERM and exit\n"
          "  -a, --applicative    use applicative order (default: normal)\n"
          "  -k, --ski            compile to S, K, I combinators and normalize\n"
          "  -t, --trace          print every reduction step\n"
          "  -n, --limit N        step limit (default: 100000)\n"
          "  -d, --demo [NAME]    list demos, or run one\n"
          "  -h, --help           show this help\n"
          "  -v, --version        show version\n"
          "\n"
          "with no -e and no -d, starts an interactive REPL.\n",
          out);
}

static void print_banner(const Options *opts) {
    printf("%sMockingbird %s%s: untyped lambda calculus & SKI combinators\n",
           col(opts, C_BOLD), MOCKINGBIRD_VERSION, col(opts, C_RESET));
    printf("%s:help for commands, :demo for demos%s\n\n",
           col(opts, C_DIM), col(opts, C_RESET));
}

static int repl(Env *env, Options *opts) {
    int interactive = isatty(STDIN_FILENO);
    if (interactive) print_banner(opts);

    char *line = NULL;
    size_t cap = 0;
    for (;;) {
        if (interactive) {
            printf("%sλ>%s ", col(opts, C_CYAN), col(opts, C_RESET));
            fflush(stdout);
        }
        ssize_t n = getline(&line, &cap, stdin);
        if (n < 0) break;
        int r = process_line(line, env, opts);
        fflush(stdout);
        if (r < 0) break;
    }
    free(line);
    return 0;
}

static int parse_limit(const char *arg, long *out) {
    char *end = NULL;
    errno = 0;
    long v = strtol(arg, &end, 10);
    if (errno || !end || *end || v <= 0) return 0;
    *out = v;
    return 1;
}

int main(int argc, char **argv) {
    Options opts;
    memset(&opts, 0, sizeof opts);
    opts.limit = DEFAULT_STEP_LIMIT;
    opts.color = isatty(STDOUT_FILENO) && getenv("NO_COLOR") == NULL;

    const char *eval_text = NULL;
    const char *demo_name = NULL;
    int demo_list = 0;

    for (int i = 1; i < argc; i++) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return 0;
        } else if (strcmp(arg, "-v") == 0 || strcmp(arg, "--version") == 0) {
            printf("mockingbird %s\n", MOCKINGBIRD_VERSION);
            return 0;
        } else if (strcmp(arg, "-a") == 0 || strcmp(arg, "--applicative") == 0) {
            opts.applicative = 1;
        } else if (strcmp(arg, "-k") == 0 || strcmp(arg, "--ski") == 0) {
            opts.ski = 1;
        } else if (strcmp(arg, "-t") == 0 || strcmp(arg, "--trace") == 0) {
            opts.trace = 1;
        } else if (strcmp(arg, "-e") == 0 || strcmp(arg, "--eval") == 0) {
            if (++i >= argc) {
                fprintf(stderr, "mockingbird: %s needs an argument\n", arg);
                return 2;
            }
            eval_text = argv[i];
        } else if (strcmp(arg, "-n") == 0 || strcmp(arg, "--limit") == 0) {
            if (++i >= argc || !parse_limit(argv[i], &opts.limit)) {
                fprintf(stderr, "mockingbird: invalid step limit\n");
                return 2;
            }
        } else if (strcmp(arg, "-d") == 0 || strcmp(arg, "--demo") == 0) {
            if (i + 1 < argc && argv[i + 1][0] != '-') demo_name = argv[++i];
            else demo_list = 1;
        } else if (arg[0] == '-') {
            fprintf(stderr, "mockingbird: unknown option '%s'\n", arg);
            print_usage(stderr);
            return 2;
        } else if (!eval_text) {
            eval_text = arg;
        } else {
            fprintf(stderr, "mockingbird: unexpected argument '%s'\n", arg);
            return 2;
        }
    }

    Env env;
    memset(&env, 0, sizeof env);

    if (demo_list) {
        list_demos();
        return 0;
    }
    if (demo_name) {
        int rc = run_demo(demo_name, &env, &opts);
        env_free(&env);
        return rc;
    }
    if (eval_text) {
        Arena a = {0};
        int rc = evaluate_text(&a, &env, eval_text, &opts);
        arena_reset(&a);
        env_free(&env);
        return rc;
    }

    int rc = repl(&env, &opts);
    env_free(&env);
    return rc;
}
