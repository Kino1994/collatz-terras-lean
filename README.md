# collatz-terras-lean

Lean 4 + Mathlib formalisations of classical structural results on the Collatz (3x+1) map:
Terras' parity theorem, the affine formula, several results of Rozier and Terracol on paradoxical
sequences, and a Farey/Eliahou-type lower bound for the first crossing of a minimal counterexample.

Everything compiles with **no `sorry`**, no `native_decide` and no extra axioms:
`lake env lean Axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`.

Toolchain: Lean `v4.33.1`, Mathlib `v4.33.1`.

## Contents

The map is `Collatz.T n = n / 2` (n even), `(3n + 1) / 2` (n odd); `oddCount k n` counts the odd
steps among the first `k`.

| Theorem | File | Statement |
|---|---|---|
| `affine_formula` | `Basic.lean` | `2^k · T^k(n) = 3^{oddCount k n} · n + ρ` for some `ρ : ℕ` |
| `terras_modEq` | `Basic.lean` | **Terras (1976)**: `n` and `m` have the same parities in the first `k` steps iff `n ≡ m [MOD 2^k]` |
| `terras_bijective` | `Basic.lean` | the parity vector `Fin (2^k) → (Fin k → Bool)` is a bijection |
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

## Build

```bash
lake exe cache get
lake build
lake env lean Axioms.lean
```

## References

- R. Terras, *A stopping time problem on the positive integers*, Acta Arith. 30 (1976).
- O. Rozier, C. Terracol, *Paradoxical behavior in Collatz sequences*, arXiv:2502.00948.
- S. Eliahou, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. 118 (1993).
- D. Barina, *Improved verification limit for the convergence of the Collatz conjecture*,
  J. Supercomputing (2025).

The formalisation was written with AI assistance and checked by the Lean kernel.

## License

Apache 2.0.
