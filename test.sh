#!/bin/sh
set -eu
cd "$(dirname "$0")"
BIN=./mockingbird

if [ ! -x "$BIN" ]; then
    echo "build first: make" >&2
    exit 1
fi

pass=0
fail=0

check() {
    desc=$1
    expected=$2
    actual=$3
    if [ "$expected" = "$actual" ]; then
        printf 'ok   %s\n' "$desc"
        pass=$((pass + 1))
    else
        printf 'FAIL %s\n--- expected\n%s\n--- got\n%s\n' "$desc" "$expected" "$actual"
        fail=$((fail + 1))
    fi
}

check_rc() {
    desc=$1
    expected=$2
    actual=$3
    if [ "$expected" = "$actual" ]; then
        printf 'ok   %s\n' "$desc"
        pass=$((pass + 1))
    else
        printf 'FAIL %s (expected rc %s, got %s)\n' "$desc" "$expected" "$actual"
        fail=$((fail + 1))
    fi
}

# 1. basic beta reduction
out=$("$BIN" -e '(\x. x) y')
exp=$(cat <<'EOF'
=> y
  [1 step]
EOF
)
check "identity application" "$exp" "$out"

# 2. capture-avoiding substitution
out=$("$BIN" -e '(\x. \y. x) y')
exp=$(cat <<'EOF'
=> λy1. y
  [1 step]
EOF
)
check "alpha renaming" "$exp" "$out"

out=$("$BIN" -e '(\x. \y. x y) y')
exp=$(cat <<'EOF'
=> λy1. y y1
  [1 step]
EOF
)
check "alpha renaming under application" "$exp" "$out"

# 3. normal order ignores a diverging argument
out=$("$BIN" -e '(\x. \y. y) ((\x. x x) (\x. x x))')
exp=$(cat <<'EOF'
=> λy. y
  [1 step]
EOF
)
check "normal order discards divergent argument" "$exp" "$out"

# 4. applicative order gets stuck on the same term
rc=0
out=$("$BIN" -a -n 100 -e '(\x. \y. y) ((\x. x x) (\x. x x))' 2>&1) || rc=$?
exp=$(cat <<'EOF'
=> (λx. λy. y) ((λx. x x) (λx. x x))
  [stopped after 100 steps]
EOF
)
check "applicative order hits the step limit" "$exp" "$out"
check_rc "limit exit status" 2 "$rc"

# 5. stopping exactly on a normal form at the limit is a success, not a timeout
rc=0
out=$("$BIN" -n 1 -e '(\x. x) y' 2>&1) || rc=$?
exp=$(cat <<'EOF'
=> y
  [1 step]
EOF
)
check "exact step limit is not a timeout" "$exp" "$out"
check_rc "exact step limit exit status" 0 "$rc"

# 6. trace
out=$("$BIN" -t -e '(\x. x) ((\x y. x) z)')
exp=$(cat <<'EOF'
  0: (λx. x) ((λx. λy. x) z)
  1: (λx. λy. x) z
  2: λy. z
=> λy. z
  [2 steps]
EOF
)
check "reduction trace" "$exp" "$out"

# 7. SKI compilation
out=$("$BIN" -k -e '\x y. y x')
exp=$(cat <<'EOF'
SKI: S (S (K S) (K I)) K
=> S (S (K S) (K I)) K
  [normal form]
EOF
)
check "bracket abstraction" "$exp" "$out"

out=$("$BIN" -k -e '(\x y. y x) a b')
exp=$(cat <<'EOF'
SKI: S (S (K S) (K I)) K a b
=> b a
  [7 steps]
EOF
)
check "SKI reduction" "$exp" "$out"

# 8. definitions, Church numerals, shadowing
out=$(printf ':def two = \\f x. f (f x)\n:def three = \\f x. f (f (f x))\n:def add = \\m n f x. m f (n f x)\nadd two three\n' | "$BIN")
exp=$(cat <<'EOF'
two = λf. λx. f (f x)
three = λf. λx. f (f (f x))
add = λm. λn. λf. λx. m f (n f x)
=> λf. λx. f (f (f (f (f x))))
  [Church 5, 6 steps]
EOF
)
check "Church numeral addition" "$exp" "$out"

out=$(printf ':def x = a\n\\x. x\nx\n' | "$BIN")
exp=$(cat <<'EOF'
x = a
=> λx. x
  [normal form]
=> a
  [normal form]
EOF
)
check "macro shadowing" "$exp" "$out"

# 8b. graph reduction: sharing, GC statistics, Church probe
out=$("$BIN" -g -e '(\x y. y x) a b')
exp=$(cat <<'EOF'
=> b a
  [7 graph steps, 35 nodes, 0 GCs]
EOF
)
check "graph reduction" "$exp" "$out"

rc=0
out=$("$BIN" -g -n 3 -e '(\x y. y x) a b' 2>&1) || rc=$?
case "$out" in
    *"stopped after 3 graph steps"*)
        printf 'ok   graph step limit\n'
        pass=$((pass + 1))
        ;;
    *)
        printf 'FAIL graph step limit\n%s\n' "$out"
        fail=$((fail + 1))
        ;;
esac
check_rc "graph limit exit status" 2 "$rc"

out=$("$BIN" -d graph)
case "$out" in
    *"Church 6, 8756 graph steps"*"7 GCs"*)
        printf 'ok   graph demo computes factorial with GC\n'
        pass=$((pass + 1))
        ;;
    *)
        printf 'FAIL graph demo computes factorial with GC\n%s\n' "$out"
        fail=$((fail + 1))
        ;;
esac

# 9. recursion in a macro definition is reported, not looped forever
out=$(printf ':def loop = loop\nloop\n' | "$BIN" 2>&1)
case "$out" in
    *"definition expansion is too deep"*)
        printf 'ok   recursive macro rejected\n'
        pass=$((pass + 1))
        ;;
    *)
        printf 'FAIL recursive macro rejected\n%s\n' "$out"
        fail=$((fail + 1))
        ;;
esac

# 10. parse errors
rc=0
out=$("$BIN" -e '(\x. x' 2>&1) || rc=$?
exp=$(cat <<'EOF'
parse error: expected ')'
  (\x. x
        ^
EOF
)
check "parse error message" "$exp" "$out"
check_rc "parse error exit status" 1 "$rc"

# 11. demos run to completion
out=$("$BIN" -d church)
case "$out" in
    *"Church 6,"*)
        printf 'ok   church demo computes factorial\n'
        pass=$((pass + 1))
        ;;
    *)
        printf 'FAIL church demo computes factorial\n'
        fail=$((fail + 1))
        ;;
esac

out=$("$BIN" -d ski)
case "$out" in
    *"SKI: S I I"*)
        printf 'ok   ski demo\n'
        pass=$((pass + 1))
        ;;
    *)
        printf 'FAIL ski demo\n'
        fail=$((fail + 1))
        ;;
esac

printf '\n%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
