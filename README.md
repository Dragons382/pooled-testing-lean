# When Is Pooled Testing Useless?

### A Pairwise Rule for Linked Infections

**Humza Anwar | Project Euclid | December 2026**

*AI-assisted mathematical research with Claude (Anthropic).*

![Lean 4](https://img.shields.io/badge/Lean_4-Verified-success)
![Axiom Audit](https://img.shields.io/badge/Axiom_Audit-4%2F4-success)
![Status](https://img.shields.io/badge/Status-Preprint-blue)

**[Read the research paper](./manuscript.pdf)** · [Formal proof](./PooledTesting.lean) · [LaTeX source](./manuscript.tex)

---

## The discovery

In 1943, Robert Dorfman introduced pooled testing as an efficient way to screen populations for disease. Instead of testing everyone individually, samples could be combined and tested together.

In 1960, mathematician Peter Ungar established a remarkable result: when infections are independent, pooling cannot outperform individual testing once the probability of infection reaches approximately **38.2%** — a threshold connected to the golden ratio.

But real infections are not necessarily independent. Families, communities, hospital wards and infectious disease outbreaks exhibit complex dependencies.

This paper removes the independence assumption and establishes an exact mathematical criterion for arbitrary joint infection distributions.

> **Pooling is useless for an entire population if and only if it is useless for every pair of individuals, conditional on every possible configuration of the remaining individuals.**

An optimization problem involving every possible adaptive testing strategy is thereby reduced to a collection of elementary probability inequalities.

## Why this matters

- **Extends a classical result from 1960.** Ungar's golden-ratio threshold emerges naturally as a special case of the more general theorem.
- **Accommodates dependent infections.** The mathematical framework allows arbitrary joint probability distributions.
- **Characterizes optimality exactly.** The criterion is both necessary and sufficient, rather than an approximation or sufficient bound.
- **Quantifies potential savings.** A separate theorem bounds how much any adaptive pooled-testing strategy can improve upon individual testing.
- **Provides machine-checked mathematics.** The principal results have been formalized and verified in Lean 4.

The central proof introduces a bottom-up decision-tree transformation that eliminates pooled tests while controlling their contribution to expected testing costs.

## The mathematical result

Let $\mu$ be a probability distribution on binary infection configurations, and let $x$ be a configuration in which individuals $i$ and $j$ are healthy.

Individual testing is optimal precisely when, for every such configuration and every ordered pair of distinct individuals,

$$
\boxed{\mu(x)\leq\mu(x+i)+\mu(x+i+j)}
$$

Here, $x+i$ denotes the configuration obtained by changing individual $i$ from healthy to infected.

### Exchangeable infections

For exchangeable infections, the criterion reduces to a Fibonacci-type inequality:

$$
w_m\leq w_{m+1}+w_{m+2}.
$$

### Recovery of Ungar's classical threshold

For independent infections with equal infection probabilities, the theorem recovers:

$$
p\geq\frac{3-\sqrt{5}}{2}\approx 0.381966.
$$

The classical golden-ratio threshold is therefore a special case of a more general pairwise optimality principle.

## Formal verification

The following results passed the recorded local Lean verification and axiom audit.

| Formal theorem | Mathematical significance |
|---|---|
| `PooledTesting.saving_bound` | Universal bound on potential testing savings |
| `PooledTesting.pooling_useless_iff` | Necessary and sufficient pairwise optimality criterion |
| `PooledTesting.exchangeable_rule` | Fibonacci-type criterion for exchangeable distributions |
| `PooledTesting.ungar_cutoff` | Recovery of the classical golden-ratio threshold |

| Verification metric | Result |
|---|---|
| Lean exit code | **0** |
| Clean axiom audits | **4/4** |
| Recorded verification time | **4.55 seconds** |
| Standard axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Dependence on `sorryAx` | None reported |

## Research status

- [x] Mathematical manuscript prepared
- [x] Principal results formalized in Lean 4
- [x] Local verification completed
- [x] Standard axiom audit completed
- [ ] Independent build reproduction
- [ ] Independent assessment of originality
- [ ] Expert mathematical review
- [ ] Peer-reviewed publication

Formal verification establishes correctness relative to the formal definitions and theorem statements. It does not independently establish originality, equivalence to every manuscript claim, or clinical applicability.

## Repository contents

| File | Description |
|---|---|
| [manuscript.pdf](./manuscript.pdf) | Full mathematical research paper |
| [manuscript.tex](./manuscript.tex) | LaTeX manuscript source |
| [PooledTesting.lean](./PooledTesting.lean) | Formal mathematical proofs |
| [verification.log](./verification.log) | Recorded successful verification |
| [original-runner.sh](./original-runner.sh) | Original verification script |
| `lean-toolchain` | Pinned Lean version |
| `lakefile.toml` | Project dependencies |

## Reproducing the verification

```bash
lake update
lake exe cache get
lake env lean PooledTesting.lean
```

The original verification runner is preserved for provenance. The certified Lean source incorporates a subsequent proof-script correction.

## Historical foundations

This research builds upon the mathematical foundations established by:

- **Robert Dorfman (1943).** The Detection of Defective Members of Large Populations. *Annals of Mathematical Statistics*, 14, 436–440.
- **Peter Ungar (1960).** The Cutoff Point for Group Testing. *Communications on Pure and Applied Mathematics*, 13, 49–54.
- **Y. C. Yao and F. K. Hwang (1988).** Individual Testing of Independent Items in Optimal Group Testing. *Probability in the Engineering and Informational Sciences*, 2, 23–29.

## About Project Euclid

Project Euclid is an independent research initiative exploring the capacity of artificial intelligence to contribute to original mathematical discovery through creative reasoning, rigorous proof construction and formal verification.

This work was developed with Claude (Anthropic), with the principal results subsequently formalized in Lean 4.

Independent scrutiny, mathematical criticism and reproducibility checks are welcomed.

---

**Author:** Humza Anwar  
**Research initiative:** Project Euclid  
**Date:** December 2026

*This is an unrefereed mathematical research preprint. The model assumes perfect tests and correctness on every possible infection configuration. It is not clinical advice.*
