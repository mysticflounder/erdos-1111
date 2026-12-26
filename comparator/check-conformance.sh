#!/usr/bin/env bash
# Offline pre-flight for the comparator gate. It does not replace a real
# leanprover/comparator run (see comparator/README.md), which also checks that
# the statements in Challenge.lean and Solution.lean are the same.
#
# Two steps for each group comparator/<Group>/:
#   1. Build the group library (the Challenge and Solution modules).
#   2. Run axiom-audit.lean: the axioms of every headline theorem must be a
#      subset of {propext, Classical.choice, Quot.sound}.
#
# Usage:
#   comparator/check-conformance.sh             # all groups
#   comparator/check-conformance.sh Headline    # only this group
set -euo pipefail

ALL_GROUPS=(Headline)

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ "$#" -gt 0 ]]; then SELECTED=("$@"); else SELECTED=("${ALL_GROUPS[@]}"); fi

for g in "${SELECTED[@]}"; do
  if [[ ! -d "comparator/$g" ]]; then
    echo "unknown group: $g (there is no directory comparator/$g)" >&2
    exit 2
  fi
done

FAILED=()
TOTAL=0

for g in "${SELECTED[@]}"; do
  AUDIT="comparator/$g/axiom-audit.lean"
  NAMES="$(grep -cE '^#print axioms' "$AUDIT" || true)"

  echo "== $g: building Challenge / Solution =="
  if ! lake build "$g"; then
    echo "FAIL[$g]: the group library did not build." >&2
    FAILED+=("$g")
    continue
  fi

  echo "== $g: axiom audit ($NAMES theorem(s)) =="
  if ! OUT="$(lake env lean "$AUDIT" 2>&1)"; then
    echo "$OUT" >&2
    echo "FAIL[$g]: $AUDIT did not run." >&2
    FAILED+=("$g")
    continue
  fi
  echo "$OUT"

  # One report per theorem, and no axiom outside the permitted set.
  GOT="$(grep -Ec "depends on axioms|does not depend on any axioms" <<<"$OUT" || true)"
  EXTRA="$(tr '\n' ' ' <<<"$OUT" | grep -oE 'depends on axioms: \[[^]]*\]' \
    | sed -e 's/.*\[//' -e 's/\]//' | tr ',' '\n' | tr -d ' ' \
    | awk 'NF && $0 != "propext" && $0 != "Classical.choice" && $0 != "Quot.sound"' || true)"
  if [[ "$NAMES" -eq 0 || "$GOT" -ne "$NAMES" || -n "$EXTRA" ]]; then
    echo "FAIL[$g]: $GOT of $NAMES reports; axioms outside the permitted set: ${EXTRA:-none}" >&2
    FAILED+=("$g")
    continue
  fi

  TOTAL=$((TOTAL + NAMES))
  echo "OK[$g]: $NAMES theorem(s) build and use only permitted axioms."
done

if [[ "${#FAILED[@]}" -ne 0 ]]; then
  echo "FAIL: ${#FAILED[@]} of ${#SELECTED[@]} groups failed: ${FAILED[*]}" >&2
  exit 1
fi

echo "OK: $TOTAL headline theorem(s) in ${#SELECTED[@]} group(s)."
echo "    That Challenge and Solution state the same theorem is checked by the comparator run."
