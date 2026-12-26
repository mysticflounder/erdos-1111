# comparator/: checking the headline theorem

This directory lets a reader check two things without trusting the project: what is claimed, and that
the claim is proved. It is a gate for the [leanprover/comparator](https://github.com/leanprover/comparator).

There is one group, `Headline/`:

| File | Purpose |
|---|---|
| `Challenge.lean` | imports **mathlib only**; restates the definition `Headline.Anticomplete` and states the theorem with a `sorry` proof |
| `Solution.lean` | imports the project, repeats the same definition and statement, and proves the theorem from `Erdos1111.erdos_1111` |
| `config.json` | the comparator configuration (theorem names, permitted axioms, nanoda on) |
| `axiom-audit.lean` | `#print axioms` for the headline theorem |
| `formalization.yaml` | metadata |

| Name | Project theorem | External hypotheses |
|---|---|---|
| `Headline.erdos_1111` | `Erdos1111.erdos_1111` | none |

The two modules use the same namespace `Headline`, because the comparator looks up each theorem under
the same full name in both.

Outside the gate: the Corollary in `proof.md` (no `d` exists for t ≥ 3 and c ≥ 5), which is not
formalized.

## Quick check

From the repository root, after `lake exe cache get`:

```bash
comparator/check-conformance.sh
```

This builds both modules and fails if the theorem uses any axiom other than `propext`,
`Classical.choice` and `Quot.sound`. It does not compare the two statements.

## Full check

The comparator exports both modules with `lean4export`, checks that the statements and all
definitions they use are the same, checks the axioms, and replays the proof in the nanoda kernel and in
the Lean kernel. Success ends with `Your solution is okay!`.

The comparator has no tag for Lean v4.37, so we build a fixed commit with our toolchain. That needs a
**one-line patch**: the `lean4export` version pinned by this commit calls `Json.Parser.anyCore.run`,
which does not exist in Lean v4.37.0. The patch replaces it with `Json.parse` in
`Export/Parse.lean`, the file that reads the exported JSON lines. Do not run `lake update`.

```bash
CMP="$(mktemp -d)/cmp"
git clone https://github.com/leanprover/comparator "$CMP"
( cd "$CMP"
  git checkout 865edc14486c3388e9225daa971da8e157488c3e
  echo 'leanprover/lean4:v4.37.0' > lean-toolchain
  lake build || true     # fetches lean4export, then stops at the line patched below
  F=.lake/packages/lean4export/Export/Parse.lean
  sed -i.bak 's/Json\.Parser\.anyCore\.run line/Json.parse line/' "$F"
  grep -q 'Json.parse line' "$F"
  lake build && lake build lean4export )

# from the root of this repository
lake build Erdos1111 Headline
COMPARATOR_LANDRUN="$CMP/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$CMP/.lake/packages/lean4export/.lake/build/bin/lean4export" \
  lake env "$CMP/.lake/build/bin/comparator" comparator/Headline/config.json
```

- `fake-landrun.sh` is the comparator's own stand-in for systems without
  [landrun](https://github.com/Zouuup/landrun), such as macOS. It does **not** sandbox anything. On
  Linux, build landrun and point `COMPARATOR_LANDRUN` at it.
- The nanoda kernel is the program `nanoda_bin`. Our Lean v4.37.0 toolchain (macOS) contains one, and
  `lake env` finds it. To use another build of [nanoda](https://github.com/ammkrn/nanoda_lib), set
  `COMPARATOR_NANODA` to its path.

The full check passed locally on macOS on 26 December 2026, with `fake-landrun.sh`, both with the
toolchain's `nanoda_bin` and with one built from nanoda_lib commit
`7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The workflow
[`../.github/workflows/comparator.yml`](../.github/workflows/comparator.yml) runs it on Linux with the
real landrun.
