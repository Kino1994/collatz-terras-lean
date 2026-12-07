# collatz-terras-lean

Lean 4 + Mathlib formalisations of classical structural results on the Collatz (3x+1) map:
Terras' parity theorem, the affine formula, several results of Rozier and Terracol on paradoxical
sequences, and a Farey/Eliahou-type lower bound for the first crossing of a minimal counterexample.

The proved library compiles with **no `sorry`**, no `native_decide` and no extra axioms:
`lake env lean Axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`.
`Challenge.lean` contains the separate, intentional statement placeholders for Comparator;
its `sorry` warnings are not dependencies of the library proofs.

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`. Every source file uses the Lean module system.

## Contents

The map is `Collatz.T n = n / 2` (n even), `(3n + 1) / 2` (n odd); `oddCount k n` counts the odd
steps among the first `k`.

| Theorem | File | Statement |
|---|---|---|
| `affine_formula` | `Basic.lean` | `2^k · T^k(n) = 3^{oddCount k n} · n + ρ` for some `ρ : ℕ` |
| `terras_modEq` | `Basic.lean` | **Terras (1976)**: `n` and `m` have the same parities in the first `k` steps iff `n ≡ m [MOD 2^k]` |
| `terras_bijective` | `Basic.lean` | the parity vector `Fin (2^k) → (Fin k → Bool)` is a bijection |
| `residue_code_iff`, `residue_code_injective` | `ResidueEncoding.lean` | at fixed shortcut length `k`, `(oddCount k n, residue k n)` determines exactly `n mod 2^k` |
| `residue_branch_update` | `ResidueEncoding.lean` | replacing an even tail after a shared prefix of length `e` by an odd step updates the residual to `3*r + 2^e` |
| `descent_add_period`, `descent_eventually_in_class` | `ResidueEncoding.lean` | descent transfers to larger representatives; coefficient contraction gives eventual descent in a class |
| `stopping_iff_residue_at_coeff` | `ResidueEncoding.lean` | at the first coefficient crossing, actual first descent is equivalent to the full affine numerator inequality |
| `iterate_T_add` | `Remainder.lean` | exact affine form: `T^j(n + 2^j t) = T^j(n) + 3^q t`, with the same `q` |
| `mul_logb_ne_int` | `Basic.lean` | `k · log₂ 3` is not an integer for `k > 0` |
| `first_crossing_envelope`, `threshold_le_Z` | `Basic.lean`, `Identity.lean` | the threshold `B_k / (2^{A_k} − 3^k)` of a first crossing is at most an explicit envelope `Z_k` |
| `Z_le_trivial` | `TrivialBound.lean` | `Z_k ≤ k / (3(2^{δ_k} − 1))`, `δ_k = ⌈k log₂ 3⌉ − k log₂ 3` |
| `rt_lemma25` | `Remainder.lean` | **Rozier–Terracol, Lemma 2.5**: `Σ_{n<2^j} E_j(n) = j·2^j/4` |
| `rt_thm24` | `Remainder.lean` | **Rozier–Terracol, Theorem 2.4**: `(3^q−2^q)/2^j ≤ E_j(n) ≤ (3^q−2^q)/2^q` |
| `rt_lemmaA1` | `Remainder.lean` | **Rozier–Terracol, Lemma A.1** (case d ≥ 1): parity vector `1^q 0^{j−q}` with `3^q < 2^j` implies `T^j(n) ≤ n` |
| `rt_dynamic_inequality` | `Paradoxical.lean` | **Rozier–Terracol, Theorem 4.2**: `T^j(n) ≥ n` implies `2^j ≤ 3^q ∏_{odd} (1 + 1/(3 m_i))` |
| `rt_cor43`, `rt_cor43_orbit`, `rt_cor44` | `RozierTerracol.lean`, `Paradoxical.lean` | **Rozier–Terracol, Corollaries 4.3–4.4** (harmonic-mean bounds) |
| `first_crossing_convergent` | `RozierTerracol.lean` | Legendre: at a first crossing with `n > 2j²/(3 ln 2)`, `A/j` is a convergent of `log₂ 3` |
| `log2_bounds`, `log3_bounds` | `Certificate.lean` | `log 2`, `log 3` enclosed to about `10⁻²⁴` |
| `no_smaller_fraction` | `Certificate.lean` | Farey certificate: `kα < p ≤ k(α + 1/(3·2^71 ln 2))` implies `k ≥ 72 057 431 991` |
| `syracuse_formula` | `Syracuse.lean` | `2^{A_k} U^k(n) = 3^k n + B_k` for the Syracuse map `U` |
| `syracuse_bound` | `Syracuse.lean` | if `n ≥ 2^71` and the coefficient `3^k/2^{A_k}` of the Syracuse orbit of `n` first drops below 1 at step `k` while `U^k(n) ≥ n`, then `k ≥ 72 057 431 991` |
| `coeff_stopping_time_le_stopping_time` | `CSTC.lean` | τ(n) ≤ σ(n): the coefficient stopping time never exceeds the stopping time (Terras) |
| `cstc_weak_of_ones_then_zeros` | `CSTC.lean` | parity vector `1^q 0^{k−q}` with `3^q < 2^k` gives `T^k(n) ≤ n` (Rozier–Terracol, Lemma A.1) |

`n ≥ 2^71` in `syracuse_bound` is an explicit **hypothesis** (the range of Barina's computational
verification); it is not proved here. The numerical bound reproduces the classical Eliahou-type
argument; it is not a new mathematical result.

`CSTC.lean` states these two results with the definitions of
`FormalConjectures/Paper/CoefficientStoppingTimeConjecture.lean`
(google-deepmind/formal-conjectures PR #9204), copied verbatim.

## Residue encoding and MathOverflow 504279

`ResidueEncoding.lean` verifies the algebraic core of the alternative encoding
discussed in [MathOverflow 504279](https://mathoverflow.net/questions/504279).
It defines the integer residual constructively and proves
`2^k * T^[k](n) = 3^(oddCount k n) * n + residue k n`.
For fixed `k`, the pair of odd count and residual is a complete encoding of the
class modulo `2^k`. The residual alone is insufficient: `n=5` and `n=23`
have residual `19` at shortcut length `5`, but different odd counts.
This example does not refute the source's encoding at a fixed odd count.

The source counts standard Collatz steps; this repository counts shortcut steps.
For a prefix ending after a halving, `m` odd transitions and `e` halvings in
the standard map correspond to `e` shortcut steps and `m` odd inputs.

The complete unbounded row generator and its claimed actual stopping times
are **not proved here**. Its residual update is verified under explicit shared
prefix and even-tail hypotheses. The missing stopping-time condition is isolated
as an exact equivalence in `stopping_iff_residue_at_coeff`: coefficient contraction
alone does not supply the required residual inequality. This is the distinction
behind [Terras's coefficient stopping time conjecture](https://mathworld.wolfram.com/CollatzStoppingTime.html).
No new resolution of that conjecture or Collatz is claimed, and no LTS solution
for `mo-504279` is submitted by this change.

Reproduce the finite, non-formal audit of the source's generator with:

```bash
python3 scripts/check_residue_rows.py
```

It checks the least eligible representative and two successors in each generated
class through `m=13`, and compares with independent, exhaustive direct-orbit
enumeration of all classes through `m=9`. All arithmetic is integer arithmetic;
these finite checks are not a proof for arbitrary `m`. The trivial start `n=1`
is excluded from descent claims. Source algorithm credit: MathOverflow user140242,
CC BY-SA 4.0; the Python adaptation includes attribution.

## Challenge / Solution

`Challenge.lean` (imports only Mathlib) states seven of these results for the shortcut map, and
`Solution.lean` proves them from the library; `comparator.json` lists them for
[Comparator](https://github.com/leanprover/comparator). `formalization.yaml` records sources,
scope, divergences from the papers and how the work was produced. In short:

- Rozier–Terracol, Lemma 2.5 is summed over `0 ≤ n < 2^j` instead of `1 ≤ n ≤ 2^j` (equal by
  periodicity of `E_j`).
- Theorem 4.2 is represented by the product inequality from its proof, and Corollaries 4.3–4.4
  by the bound `h ≤ 1/(2^{j/q} − 3)` derived at the start of the proof of Corollary 4.4.
- Lemma A.1 is proved only in its acyclic case (`T^j(n) = n + d`, `d ≥ 1`); the circuit case
  `T^j(n) = n`, which the paper settles by citing transcendence results, is not covered.
- The orbit statements do not assume `n > 2` and do not exclude the trivial cycle.

## Related formalizations

These results were already formalized elsewhere; this repository is an independent development,
not the first one:

- [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool): Terras (`Collatz/Terras.lean`) and
  Rozier–Terracol Theorem 2.4, Lemmas 2.5 and 3.1, Theorem 3.2 and Corollary 3.3
  (`Collatz/RozierTerracolParadox.lean`).
- [rwst/lean-code](https://github.com/rwst/lean-code): a much larger Rozier–Terracol development,
  including the exact product identity behind Theorem 4.2 and its harmonic-mean forms
  (`RT/ProductIdentity.lean`), and results on circuits and paradoxical sequences
  (`paradoxical/`).
- [bohemian-miser/solve-collatz](https://github.com/bohemian-miser/solve-collatz) and
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): Terras'
  parity results.

## Build

```bash
lake exe cache get
lake build
lake env lean Axioms.lean
```

## References

- R. Terras, *A stopping time problem on the positive integers*, Acta Arith. 30 (1976).
- O. Rozier, C. Terracol, *Paradoxical behavior in Collatz sequences*, arXiv:2502.00948 (v5),
  Discrete Math. 349 (2026) 115167.
- S. Eliahou, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. 118 (1993).
- D. Barina, *Improved verification limit for the convergence of the Collatz conjecture*,
  J. Supercomputing (2025).

## Authorship and process

Formalisation by Kino1994, who chose the results and checked the statements against the
papers. The Lean proofs were written with an AI agent (Claude Code, model `claude-opus-5-5`)
and are checked by the Lean kernel; no other review has taken place. Earlier exploratory
conversations with ChatGPT and with Claude (claude.ai) about the Collatz problem pointed to some
of these directions; they produced none of the Lean code. No new mathematics is
claimed: everything here formalizes published results.

## License

Apache 2.0.
