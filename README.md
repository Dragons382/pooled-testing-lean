# When Is Pooled Testing Useless?
### A Pairwise Rule for Linked Infections

**Humza Anwar | Project Euclid | December 2026**

![Lean](https://img.shields.io/badge/Lean-4-blue)
![Axiom Audit](https://img.shields.io/badge/Axiom%20Audit-4%2F4-brightgreen)
![Proof Status](https://img.shields.io/badge/Formal%20Verification-Passed-brightgreen)

## Abstract

In 1960, Ungar established the exact threshold at which
individual testing becomes optimal under independent
and identically distributed infections.

This work removes the independence assumption,
establishing an exact necessary and sufficient condition
for individual testing to be optimal among all correct
adaptive group-testing strategies under arbitrary joint
infection distributions.

## Principal theorem

Let μ be any joint probability distribution over
infection configurations. Individual testing is optimal
if and only if, for every configuration x and every
ordered pair of distinct uninfected individuals i,j,

$$
\mu(x)\leq\mu(x+i)+\mu(x+i+j).
$$

This reduces a global optimization problem over adaptive
decision trees to local comparisons between configurations.

## Mathematical contributions

| Result | Description | Lean verification |
|---|---|---|
| Universal savings bound | Bounds the maximum benefit of pooled testing under arbitrary joint laws | Passed |
| Pairwise optimality theorem | Necessary and sufficient condition for individual testing to be optimal | Passed |
| Exchangeable distributions | Fibonacci-type criterion for symmetric infection laws | Passed |
| Ungar cutoff | Recovers the classical independent-infection threshold | Passed |

For exchangeable distributions, the criterion becomes

$$
w_m\leq w_{m+1}+w_{m+2}.
$$

For equal independent infection probabilities, it recovers

$$
p \geq \frac{3-\sqrt{5}}{2} \approx 0.381966
$$

## Research manuscript

- [Read the mathematical paper (PDF)](manuscript.pdf)
- [LaTeX source](manuscript.tex)
- [Complete Lean formalization](PooledTesting.lean)
- [Verification transcript](verification.log)

## Formal verification

All four principal declarations passed local Lean
verification using only standard axioms.

| Declaration | Status |
|---|---|
| PooledTesting.saving_bound | PASS |
| PooledTesting.pooling_useless_iff | PASS |
| PooledTesting.exchangeable_rule | PASS |
| PooledTesting.ungar_cutoff | PASS |

    LEAN EXIT: 0
    CLEAN AXIOM AUDITS: 4 / 4
    ELAPSED: 4.55s

Permitted axioms:

- propext
- Classical.choice
- Quot.sound

No sorryAx occurs in the four audited declarations.

## Reproducing the verification

The project uses a pinned Lean toolchain and Mathlib
dependency configuration.

For a fresh clone:

```bash
git clone https://github.com/Dragons382/pooled-testing-lean.git
cd pooled-testing-lean
lake exe cache get
lake env lean PooledTesting.lean
```

The committed `lake-manifest.json` records resolved
dependency versions. Preserve this lockfile when reproducing
the original environment; avoid running `lake update`
unless intentionally changing dependencies.

Independent clean-environment reproduction remains pending.

The original runner and verification records are preserved
for provenance.

## Significance

The result provides a mathematical framework for
understanding when pooled testing ceases to be beneficial
even when infections are statistically dependent.

Potential areas of relevance include epidemiological
screening, diagnostic testing, industrial inspection,
probability theory and combinatorial optimization.

The model assumes perfect tests and exact classification
of every possible infection configuration. It does not
constitute a clinical recommendation.

## Research transparency

This work was developed through Project Euclid using
AI-assisted mathematical discovery, proof construction
and formal verification with Claude and ChatGPT.

The four principal formal declarations have passed
local Lean verification. Independent novelty assessment
and human peer review remain pending.

## References

- Dorfman, R. (1943). The detection of defective members
  of large populations. Annals of Mathematical Statistics.
- Ungar, P. (1960). The cutoff point for group testing.
  Communications on Pure and Applied Mathematics.
- Yao, Y. C. and Hwang, F. K. (1988). Individual testing
  of independent items in optimal group testing.
- Aldridge, M., Johnson, O. and Scarlett, J. (2019).
  Group testing: An information theory perspective.

## Project Euclid

An independent research initiative exploring AI-assisted
mathematical discovery, rigorous proof construction
and reproducible formal verification.

[GitHub — Dragons382](https://github.com/Dragons382)


## Formalization scope

The four principal Lean declarations have passed local
kernel verification and standard axiom audits.

For transparent mathematical review, the repository provides:

- [Complete formal source](./PooledTesting.lean)
- [Formalization scope report](./formalization-scope.txt)
- [Elaborated theorem signatures and axiom audit](./scope-verification.log)

The intended mathematical model permits arbitrary finite
adaptive decision trees, arbitrary nonempty pools,
arbitrary joint infection distributions, and requires
correct classification on every binary infection
configuration, including configurations of probability zero.

Independent reviewers are invited to check the precise
correspondence between these manuscript assumptions and
the Lean definitions and theorem signatures.

The four successful axiom audits establish the formal
declarations relative to their definitions. They do not,
by themselves, establish full semantic correspondence
with every claim in the manuscript.

Corollary 5 and the numerical examples are not included
in the reported four-declaration certification.
