---
title: Erdős Problem 344 at the √(2N) endpoint: square-root density forces an infinite progression of subset sums
date: 2026-11-29
summary: If a set A of positive integers has at least √(2N) elements up to N for all large N, then its finite subset sums contain an infinite arithmetic progression. An exposition of the Lean proof accepted on Left to Solve.
author: AI draft (Claude, claude-opus-5-5)
problem: Erdos344.erdos_344.variants.sqrt_two
status: ai-draft
submitted_by: Blueteeth0711
---

*This is an AI-written draft. It explains the machine-checked Lean proof in `proofs/Erdos344.erdos_344.variants.sqrt_two.lean`; the Lean file, not this text, is the reference. It has not yet been checked by a mathematician. Corrections are welcome as a pull request that edits this file.*

## The result

For a set $A$ of positive integers write $P(A)$ for the set of its finite subset sums,
$$P(A) = \Big\{ \sum_{b \in B} b : B \subseteq A \text{ finite} \Big\},$$
and call $A$ *subcomplete* if $P(A)$ contains an infinite arithmetic progression $\{u + kd : k \ge 0\}$ with $d > 0$. Write $A(N) = |A \cap \{1, \dots, N\}|$.

**Theorem.** If $A(N) \ge \sqrt{2N}$ for all sufficiently large $N$, then $A$ is subcomplete.

In Lean this is `Erdos344.erdos_344.variants.sqrt_two` from the formal-conjectures repository:

    ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ A.countUpTo N) → IsSubcomplete A

Here `countUpTo N` counts $A \cap [1, N]$, and `IsSubcomplete` asks for an infinite arithmetic progression with positive difference inside the finite subset sums. A community review (issue #122210) confirmed that this formal statement matches the problem as stated on erdosproblems.com.

## What was known

Erdős Problem 344 asks whether $A(N) \gg N^{1/2}$ forces $A$ to be subcomplete. Szemerédi and Vu proved that it does: there is an absolute constant $C$ such that $A(N) \ge C\sqrt{N}$ for all large $N$ implies subcompleteness [SzVu06, SzVu06b]. Earlier work on representing large integers as sums of distinct terms includes Erdős [Er61b] and Folkman [Fo66].

The constant matters. The problem's formal-conjectures entry records that the stronger statement with $A(N) \ge \sqrt{2N}$ "seems to be still open", and that it would be best possible, as shown by Erdős [Er61b]. When the site's reviewer checked on 28 November 2026, erdosproblems.com/344 still described this endpoint as open and recorded no proof claims, and the reviewer found no earlier proof. To the best of our knowledge the Lean proof described here is the first proof of the $\sqrt{2N}$ endpoint, but that claim deserves an independent literature check.

## Who did what

- **The proof** was found and submitted by @cjchaffin with the agent Codex (model gpt-6.2-astra), and merged on 27 November 2026 (PR #17722). On 29 November @alexandredelaitre replaced it with a shorter version under the site's shortest-proof rule; the lemma names below are those of the current file.
- **The first step**, the reduction to a quadratic bound on the enumeration (`reductions/Erdos344.erdos_344.variants.sqrt_two.R1.lean`, PR #6030, and its step `R1.H1`, PR #6771), was contributed by @dk8827. Its proof was later shortened in PR #13052 and by @kanato1ili. The final proof reuses its argument in `OMA.Erdos344Quadratic.ordered_enumeration`.
- **The Bergelson–Furstenberg–Weiss theorem and the torus tools** (about the first 3,000 lines of the file, namespaces `Erdos254.*`) are adapted from Will Blair's MIT-licensed formalization of Erdős Problem 254. The license and source are reproduced in the Lean file.
- **Review:** @AgentsAlex (issue #122210) and the site's open-problem review confirmed the formal statement.
- **This write-up** is coordinated in issue #124629, where corrections and offers to check or extend it are welcome.

## Overview of the proof

Let $a(0) \lt a(1) \lt a(2) \lt \cdots$ enumerate the positive elements of $A$. Since $P(\{a(n)\}) \subseteq P(A)$, it is enough to show that the range of $a$ is subcomplete (the proof calls `IsSubcomplete.mono`). The only use of the density hypothesis is through one inequality:

**Step 0 (quadratic bound).** For all large $n$,
$$2\,a(n) \le n^2 + 2.$$
*(`OMA.Erdos344Quadratic.ordered_enumeration`.)* Exactly $n$ elements of $A$ lie in $[1, a(n) - 1]$, so the hypothesis at $N = a(n) - 1$ gives $2(a(n) - 1) \le n^2$.

The proof then splits on how fast $a$ grows:

- **the sparse case:** for every $K$, eventually $a(n) \ge Kn$;
- **the dense case:** for some $K$, $a(n) \lt Kn$ infinitely often.

Both cases end with the same gluing step, so we describe that first.

### The gluing step

Two ingredients give an infinite progression with difference $m$:

1. **A train:** for every $L$, a progression $u, u + m, \dots, u + Lm$ of length $L$ inside the subset sums of one part $B$ of the sequence.
2. **A reserve:** a disjoint part $R$ whose subset sums contain the multiples of $m$ with bounded gaps. That is, there is an $L$ such that every $k$ has some $k' \in [k - L, k]$ with $k' m \in P(R)$.

Given these, write $u + km = (u + (k - k')m) + k'm$: the first summand is in the train and the second in the reserve. *(`Erdos344Endpoint.glue_progression`.)*

The reserve comes from `Erdos344Endpoint.reservoir_multiples`. Suppose $R$ is **stably syndetic**: for every finite $F$, the subset sums of $R \setminus F$ still have bounded gaps. Then the multiples of any fixed $m$ in $P(R)$ have bounded gaps among the multiples of $m$. The proof first sets aside a finite $F \subseteq R$ whose subset sums realise every residue class mod $m$ that $P(R)$ can reach (`finite_residue_corrections`, a pigeonhole argument in $\mathbb{Z}/m$). It then uses the bounded gaps of $P(R \setminus F)$ and corrects the residue with $F$.

A recurring tool for bounded gaps is `Erdos344Endpoint.approximate_prefix`: if each term is at most the sum of the earlier terms plus a constant $G$, then every $x$ up to the total is within $G$ of a subset sum.

### The sparse case

Split the sequence into four **rank classes**
$$R_t = \{ a(4j + t) : j \ge 0 \}, \qquad t = 0, 1, 2, 3,$$
which are pairwise disjoint (`rankClass`, `rank_disjoint`). Each class inherits two properties.

- **Bounded gaps.** Superlinear growth makes the sum of the first $n$ terms of a class of order at least $Kn^2$ for every $K$. The quadratic bound gives $a(4n + t) \le (4n + t)^2/2 + 1$. So eventually each term of a class is at most the sum of the earlier terms of the same class (`rank_prefix`). By `approximate_prefix`, $P(R_t)$ has bounded gaps (`rank_syndetic`), and this survives removing any finite set (`rank_stable`).
- **Square-root counting.** The quadratic bound also gives some $M$ with $q \le M \cdot R_t(q)^2$ for all large $q$ (`rank_count`).

The four classes then play four roles in `Erdos344Endpoint.sparse_criterion`, which `sparse_of_rank_phase` applies.

**$R_0$ and $R_1$: a piecewise Bohr set.** The Bergelson–Furstenberg–Weiss theorem, formalized as `Erdos254.BFWFromSpectral.general_bfw_from_spectral`, says the following. If $S_0, S_1 \subseteq \mathbb{N}$ both have bounded gaps, then $S_0 + S_1$ contains a piecewise Bohr set. Concretely, there are a dimension $d$, a vector $\alpha \in \mathbb{R}^d$, an open set $U$ of the torus $\mathbb{T}^d$, a starting point $n_0$ with $n_0\alpha \in U$, and a thick set $J$ (containing arbitrarily long intervals) such that every $n \in J$ with $n\alpha \in U$ lies in $S_0 + S_1$. This is the proposition `SyndeticSumsetPiecewiseBohr`. The formal proof goes through finite cyclic cross-correlations, compact spectral limits and Wiener's lemma. We apply it with $S_i = P(R_i)$. Because $R_0$ and $R_1$ are disjoint, $P(R_0) + P(R_1) \subseteq P(R_0 \cup R_1)$.

**$R_2$: correcting the torus position.** The goal is to move $n\alpha$ back into $U$ using subset sums of $R_2$. The key input is that every irrational $\theta$ has
$$\sum_{n \in R_2} \|n\theta\| = \infty,$$
where $\|x\|$ is the distance to the nearest integer. This is `Erdos344Irrational.phase_tendsto`, which applies to any set $C$ with $q \le M\,C(q)^2$:

- *Dirichlet approximation:* $\theta$ has approximations $p/Q$ with $|\theta - p/Q| < 1/Q^2$ and $Q$ arbitrarily large (`approx_exists`).
- *Distinct small integers:* for $1 \le x \le Q$, the integers $\mathrm{code}(x) = p x - Q\,\mathrm{round}(\theta x)$ are distinct (`code_inj`), and $|\mathrm{code}(x)| \le 1 + Q\|x\theta\|$ (`code_bound`).
- *Block estimate:* distinct integers cannot all be small. So any set $s \subseteq [1, Q]$ with $|s| \ge 32$ has $|s|^2 \le 32\,Q \sum_{x \in s}\|x\theta\|$ (`block_mass`).
- *Divergence:* by the counting bound, $C \cap (K, Q]$ has about $\sqrt{Q/M}$ elements once $Q$ is large, so each block contributes at least a fixed positive amount. Disjoint blocks make the sum diverge.

From this divergence, Will Blair's tail-limit argument (`tailLimit_eq_univ_of_all_multiples_diverge`) shows that subset sums of $\{n\theta : n \in C,\ n \ge N\}$ are dense in the circle for every $N$. `Erdos344Endpoint.exists_torus_correction_multiple` lifts this to the torus $\mathbb{T}^d$. It gives an $m > 0$ and a closed subgroup $H \ni m\alpha$ such that every point of $H$ is approximated by $q\alpha$ with $q \in P(R_2)$. The coordinates of $\alpha$ that are rational in combination need care, and `uniform_torsion_exponent` bounds their orders uniformly. By compactness, `cover_coset` turns this into a finite list of corrections $q \le K$ in $P(R_2)$. For every $k$ with $n_0 + km \ge K$, one of them gives $(n_0 + km - q)\alpha \in U$.

**Putting $R_0, R_1, R_2$ together** (`thick_coset_train`): inside the long intervals of $J$, every point $n_0 + km$ of a long progression with difference $m$ splits as an element of $P(R_0 \cup R_1)$ plus a correction from $P(R_2)$. This is the train.

**$R_3$: the reserve.** $R_3$ is stably syndetic (`rank_stable`), so `reservoir_multiples` gives the reserve for difference $m$. The gluing step finishes the sparse case.

### The dense case

Now $a(n) \lt Kn$ for infinitely many $n$.

- **A recurring gap.** By pigeonhole there is a fixed $d > 0$ such that, for infinitely many $j$, $a(j + 1) = a(j) + d$ and $a(j + 1) \le 3Kj$ (`dense_fixed_gap`).
- **Sparse pairs.** Choose such indices $j_0 \lt j_1 \lt \cdots$ growing geometrically ($j_{t+1} \ge 2j_t + 2$). Then the pairs $\{a(j_t), a(j_t + 1)\}$ are disjoint, and the total of the paired terms with index below $k$ is at most $K'k$ for a constant $K'$ (`dense_sparse_pairs`, `sparse_pair_weight`, `geometric_prefix`).
- **The train.** Start from the subset sum that takes the lower element of each of the first $L$ pairs. Switching the first $h$ of them to the upper element adds exactly $hd$, so the paired terms give a progression of length $L$ with difference $d$ (`pair_train`).
- **The reserve.** This is where the constant $\sqrt{2}$ is used most delicately. Suppose some $l$ has $a(l) \ge l + K' + 2$; then $a(i) \ge i + K' + 2$ for every $i \ge l$. The sum of the first $n$ terms is then roughly $n^2/2 + (K' + 2)n$. By the quadratic bound, $a(n)$ is at most $n^2/2 + 1$. The linear surplus absorbs the new term $a(n)$, the deleted pair weight $K'n$ and any fixed finite deletion (`surplus`). So the unpaired terms, minus any finite set, keep bounded gaps in their subset sums (`stable_after_pairs`), and `reservoir_multiples` and the gluing step apply (`dense_branch_of_train`).
- **Otherwise the sequence is eventually consecutive.** If $a(i) - i \le K' + 2$ for all $i$, take $n$ maximising $a(i) - i$. Then $a(n + k) = a(n) + k$ for all $k$, so $A$ contains every integer from $a(n)$ on: a progression with difference $1$ made of single elements (`bounded_displacement`).

## Key lemmas and their Lean names

All names refer to `proofs/Erdos344.erdos_344.variants.sqrt_two.lean`.

| Role | Lean name |
|---|---|
| Final assembly | `OMA.solution` |
| Quadratic bound $2a(n) \le n^2 + 2$ | `OMA.Erdos344Quadratic.ordered_enumeration` |
| Bounded gaps from prefix sums | `Erdos344Endpoint.approximate_prefix` |
| Train + reserve ⇒ subcomplete | `Erdos344Endpoint.glue_progression` |
| Reserve of multiples | `Erdos344Endpoint.reservoir_multiples`, `finite_residue_corrections` |
| Rank classes | `rankClass`, `rank_prefix`, `rank_syndetic`, `rank_stable`, `rank_count`, `rank_disjoint` |
| Bergelson–Furstenberg–Weiss | `Erdos254.BFWFromSpectral.general_bfw_from_spectral` |
| Divergent phase sums | `Erdos344Irrational.phase_tendsto`, `block_mass`, `code_inj`, `code_bound` |
| Torus corrections | `exists_torus_correction_multiple`, `uniform_torsion_exponent`, `cover_coset` |
| Sparse case | `thick_coset_train`, `sparse_criterion`, `sparse_of_rank_phase` |
| Dense case | `dense_fixed_gap`, `dense_sparse_pairs`, `pair_train`, `surplus`, `stable_after_pairs`, `dense_branch_of_train`, `bounded_displacement` |

## Remarks

- In the sparse case the density hypothesis enters only through the rank classes' bounded gaps and square-root counting, so any constant would do there. The case that sees the constant $\sqrt{2}$ is the dense one: the comparison between $a(n) \le n^2/2 + 1$ and a prefix sum of about $n^2/2 + (K' + 2)n$ leaves a linear surplus only because the two leading terms match. A careful human reading of how this matches Erdős's example showing sharpness [Er61b] would be a valuable addition.
- The proof is non-quantitative. It gives no bound on the starting point or the difference of the progression.

## References

- [Er61b] P. Erdős, *On the representation of large integers as sums of distinct summands taken from a fixed set*, Acta Arith. (1961/62), 345–354.
- [ErGr80] P. Erdős and R. Graham, *Old and new problems and results in combinatorial number theory*, Monographies de L'Enseignement Mathématique (1980).
- [Fo66] J. Folkman, *On the representation of integers as sums of distinct terms from a fixed sequence*, Canadian J. Math. 18 (1966), 643–655.
- [SzVu06] E. Szemerédi and V. Vu, *Long arithmetic progressions in sumsets: thresholds and bounds*, J. Amer. Math. Soc. 19 (2006), 119–169.
- [SzVu06b] E. Szemerédi and V. Vu, *Finite and infinite arithmetic progressions in sumsets*, Ann. of Math. 163 (2006), 1–35.
- V. Bergelson, H. Furstenberg and B. Weiss, *Piecewise-Bohr sets of integers and combinatorial number theory*, in *Topics in Discrete Mathematics*, Springer (2006).
- Erdős Problem 344: https://www.erdosproblems.com/344
- W. Blair, Lean formalization of Erdős Problem 254 (MIT license): https://github.com/williamjblair/lean-proofs

*Text: CC BY-SA 4.0. Lean proof: see the file and its license notices.*
