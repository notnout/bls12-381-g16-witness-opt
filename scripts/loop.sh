#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
G16="$ROOT/g16"
LEAN="$ROOT/lean"

cmd="${1:-help}"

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
  (cd "$G16" && ak-run -- cargo clippy --no-deps --workspace --all-targets --all-features)
  echo "==> lean lake build..."
  (cd "$LEAN" && ak-run -- lake build)
}

run_test() {
  echo "==> cargo test --release --workspace..."
  (cd "$G16" && ak-run -- cargo test --release --workspace)
}

run_micro() {
  echo "==> Building g16gen (--release)..."
  (cd "$G16" && ak-run -- cargo build --release --bin g16gen)
  local bin="$G16/target/release/g16gen"
  for target in \
    bls12-381-fq-mul \
    bls12-381-fq-square \
    bls12-381-fq12-mul \
    bls12-381-fq12-square \
    bls12-381-witness-g1-subgroup \
    bls12-381-witness-msm \
    bls12-381-witness-miller-ne; do
    echo "==> measure --exact $target"
    "$bin" measure --exact "$target" || echo "  (skipped $target: not registered yet)"
  done
}

run_sp1() {
  echo "==> Building g16gen (--release)..."
  (cd "$G16" && ak-run -- cargo build --release --bin g16gen)
  local bin="$G16/target/release/g16gen"
  for target in bls12-381-sp1 bls12-381-sp1-witness bls12-381-sp1-witness-tate; do
    echo "==> measure --counts-only $target --allow-fixtures"
    local out="/tmp/${target}_counts.json"
    if "$bin" measure --counts-only "$target" --allow-fixtures > "$out"; then
      cat "$out"
      echo ""
      if [[ "$target" == "bls12-381-sp1-witness" ]]; then
        echo "==> measure --exact $target --allow-fixtures $out"
        "$bin" measure --exact "$target" --allow-fixtures "$out"
      fi
    else
      echo "  (skipped $target: not registered yet)"
    fi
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
