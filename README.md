# When Is Pooled Testing Useless?

## A Pairwise Rule for Linked Infections

Project Euclid — December 2026

AI-assisted mathematical research on adaptive group
testing under dependent infection distributions.

### Formally verified results

- PooledTesting.saving_bound
- PooledTesting.pooling_useless_iff
- PooledTesting.exchangeable_rule
- PooledTesting.ungar_cutoff

### Verification

- Lean exit code: 0
- Clean axiom audits: 4/4
- Verification time: 4.55 seconds
- Standard axioms only:
  propext, Classical.choice, Quot.sound

### Repository contents

- PooledTesting.lean: certified mathematical source
- manuscript.pdf: original research manuscript
- verification.log: successful local audit
- original-runner.sh: original verification script
- lean-toolchain: pinned Lean version
- lakefile.toml: pinned mathlib dependency

The original runner and manuscript are preserved
for provenance. The certified Lean source includes
the subsequent proof-script correction.

### Reproduction

    lake update
    lake exe cache get
    lake env lean PooledTesting.lean

Independent novelty assessment, standalone build
reproduction and human peer review remain pending.

This is mathematical research, not clinical advice.
