#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
G16="$ROOT/g16"
LEAN="$ROOT/lean"

cmd="${1:-help}"

run_cmd() {
  if command -v ak-run >/dev/null 2>&1; then
    ak-run -- "$@"
  else
    "$@"
  fi
}

check_retired_symbols() {
  echo "==> Checking for retired BN254 symbols..."
  if grep -rniE --exclude-dir=.git --exclude-dir=target --include='*.rs' --include='Cargo.toml' \
    'bn[-_ ]?(254|128)|fp254|ate_loop_count|mul_by_034' "$G16"; then
    echo "ERROR: retired BN254 symbol found!" >&2
    exit 1
  fi
  echo "OK: 0 retired symbols"
}

run_check() {
  check_retired_symbols
  echo "==> cargo fmt --check..."
  (cd "$G16" && cargo fmt --check)
  echo "==> cargo clippy..."
  (cd "$G16" && run_cmd cargo clippy --no-deps --workspace --all-targets --all-features -- -D warnings -A clippy::chunks_exact_to_as_chunks)
  echo "==> lean lake build..."
  (cd "$LEAN" && run_cmd lake build)
}

run_test() {
  echo "==> cargo test --release --workspace..."
  (cd "$G16" && run_cmd cargo test --release --workspace)
}

run_micro() {
  echo "==> Building g16gen (--release)..."
  (cd "$G16" && run_cmd cargo build --release --bin g16gen)
  local bin="$G16/target/release/g16gen"
  for target in \
    bls12-381-fq-mont-reduce \
    bls12-381-fq-mul \
    bls12-381-fq-square \
    bls12-381-fq12-mul \
    bls12-381-fq12-square \
    bls12-381-witness-g1-subgroup \
    bls12-381-witness-gt-exp \
    bls12-381-witness-miller-ne; do
    echo "==> measure --exact $target"
    "$bin" measure --exact "$target"
  done
}

run_sp1() {
  echo "==> Building g16gen (--release)..."
  (cd "$G16" && run_cmd cargo build --release --bin g16gen)
  local bin="$G16/target/release/g16gen"
  echo "==> measure --counts-only bls12-381-sp1 --allow-fixtures"
  "$bin" measure --counts-only bls12-381-sp1 --allow-fixtures
  for target in bls12-381-sp1-witness bls12-381-sp1-witness-tate; do
    echo "==> measure --exact $target --allow-fixtures"
    "$bin" measure --exact "$target" --allow-fixtures
  done
}

case "$cmd" in
  check) run_check ;;
  test) run_test ;;
  micro) run_micro ;;
  sp1) run_sp1 ;;
  all)
    run_check
    run_test
    run_micro
    run_sp1
    ;;
  *)
    echo "Usage: $0 <check|test|micro|sp1|all>"
    exit 2
    ;;
esac
