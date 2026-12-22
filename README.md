# Mockingbird

A tiny untyped lambda calculus and SKI combinator machine in one C file, with no dependencies beyond libc.

The mockingbird is the bird that calls itself: `M = λx. x x`. Feed it to itself and you get `M M`, the smallest term that never stops. That is the whole spirit of this thing: a few rules, no types, no hurry.

## Build

```sh
make
```

That produces a single binary, `mockingbird`. There is nothing else to install. For a quick check:

```sh
make test
```

## Try it

```sh
./mockingbird
```

```
Mockingbird 1.0.0: untyped lambda calculus & SKI combinators
:help for commands, :demo for demos

λ> :def two = \f x. f (f x)
two = λf. λx. f (f x)
λ> :def three = \f x. f (f (f x))
three = λf. λx. f (f (f x))
λ> :def add = \m n f x. m f (n f x)
add = λm. λn. λf. λx. m f (n f x)
λ> add two three
=> λf. λx. f (f (f (f (f x))))
  [Church 5, 6 steps]
```

Church numerals are recognized on the way out, so the result is annotated with its value. `false` and Church `0` are the same term (`λx. λy. y`), and the tool will tell you so.

One-shot evaluation works too:

```sh
$ ./mockingbird -e '(\x. \y. x) y'
=> λy1. y
  [1 step]
```

The fresh name `y1` is not a quirk: the argument `y` must not be captured by the inner binder `λy`, so that binder is renamed.

### Reduction order matters

Normal order (the default) only substitutes into a function body, so an unused divergent argument is never evaluated:

```sh
$ ./mockingbird -e '(\x. \y. y) ((\x. x x) (\x. x x))'
=> λy. y
  [1 step]
```

Applicative order evaluates arguments first, and the same term never reaches a normal form:

```sh
$ ./mockingbird -a -n 1000 -e '(\x. \y. y) ((\x. x x) (\x. x x))'
=> (λx. λy. y) ((λx. x x) (λx. x x))
  [stopped after 1000 steps]
```

### From lambdas to birds

`-k` compiles a lambda term to the SKI combinatory basis and reduces it with `S x y z -> x z (y z)`, `K x y -> x`, `I x -> x`:

```sh
$ ./mockingbird -k -e '\x y. y x'
SKI: S (S (K S) (K I)) K
=> S (S (K S) (K I)) K
  [normal form]

$ ./mockingbird -k -e '(\x y. y x) a b'
SKI: S (S (K S) (K I)) K a b
=> b a
  [7 steps]
```

The translation is bracket abstraction with an eta rule:

```
[x] x     = I
[x] M     = K M           (x not free in M)
[x] (M N) = S [x]M [x]N
[x] (M x) = M             (x not free in M)
```

Because abstraction only ever sees a combinator term, variables really do disappear. Free variables are kept as atoms, so you can apply a compiled bird to constants like `a` and `b`.

## Commands

| Command | Meaning |
| --- | --- |
| `TERM` | Normalize a lambda term using normal order |
| `:app TERM` | Normalize using applicative order |
| `:ski TERM` | Compile to SKI combinators and normalize |
| `:trace TERM` | Print every beta-reduction step |
| `:def NAME = TERM` | Define a macro, expanded wherever `NAME` appears free |
| `:defs` | List defined macros |
| `:limit N` | Set the step limit (default 100000) |
| `:demo [NAME]` | List demos, or run one |
| `:help`, `:quit` | Help, exit |

Input accepts both ASCII `\x. ...` and Unicode `λx. ...`. Multi-binder sugar is supported: `\f x. f x` means `λf. λx. f x`. A lambda used as an argument needs parentheses, as in `f (\x. x)`.

## Demos

```sh
./mockingbird -d
```

```
available demos:
  church       Church numerals and arithmetic
  logic        booleans and pairs
  divergence   normal order vs applicative order
  ski          bracket abstraction to S, K, I
```

`church` builds successor, addition, multiplication, exponentiation, predecessor, `iszero`, and factorial via the `Y` combinator. `fact three` reduces to Church `6` in 646 beta steps.

Run one with `./mockingbird -d church`, or from the REPL with `:demo church`. Demo definitions stay in the environment afterwards, so you can keep playing with them.

## Options

```
-e, --eval TERM      evaluate TERM and exit
-a, --applicative    use applicative order (default: normal)
-k, --ski            compile to S, K, I combinators and normalize
-t, --trace          print every reduction step
-n, --limit N        step limit (default: 100000)
-d, --demo [NAME]    list demos, or run one
-h, --help           show help
-v, --version        show version
```

Without `-e` or `-d` the REPL starts. Piped input works without prompts, which is what the test suite uses.

## Notes on the implementation

- **Terms** are immutable trees allocated in an arena; one arena is thrown away after each expression.
- **Substitution** is capture-avoiding: a binder is alpha-renamed when it would capture a variable from the replacement.
- **Normal order** is leftmost-outermost, including under binders. **Applicative order** is leftmost-innermost.
- **SKI reduction** flattens the application spine and rewrites the leftmost redex, so `S`, `K`, and `I` rules behave as expected without graph machinery.
- **Macros** (`:def`) are expanded at parse time, respecting shadowing by lambda binders. A self-referential macro is rejected via a depth limit.
- **The step limit** stops runaway terms and returns exit status 2; a term that reaches normal form on the exact last allowed step still counts as success.

## License

MIT. See [LICENSE](LICENSE).
