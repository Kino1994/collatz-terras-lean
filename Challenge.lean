module

public import Mathlib

/-!
# Terras periodicity and the Rozier–Terracol bounds for the Collatz map

We work with the shortcut Collatz (Terras) map `T(n) = n/2` for even `n` and
`T(n) = (3n + 1)/2` for odd `n`. For `j` steps starting at `n`, `q = oddCount j n` is the
number of odd iterates among `T^0(n), …, T^{j-1}(n)`. The affine form
`T^j(n) = (3^q / 2^j) · n + E_j(n)` defines the remainder `E_j(n)` of Rozier and Terracol.

The statements below are:

* `parity_iff_modEq` — **Terras (1976)**: two integers have the same parities during the first
  `k` steps iff they are congruent modulo `2^k`.
* `iterate_add_two_pow` — the exact affine periodicity behind it:
  `T^j(n + 2^j t) = T^j(n) + 3^q t`, with the same `q`.
* `sum_remainder` — **Rozier–Terracol, Lemma 2.5**: the remainders over one period sum to
  `j · 2^j / 4` (mean `j/4`). The paper averages over `1 ≤ n ≤ 2^j`; here the period is
  `0 ≤ n < 2^j`, which gives the same sum because `E_j` is `2^j`-periodic.
* `remainder_bounds` — **Rozier–Terracol, Theorem 2.4**:
  `(3^q − 2^q)/2^j ≤ E_j(n) ≤ (3^q − 2^q)/2^q`.
* `le_of_ones_then_zeros` — **Rozier–Terracol, Lemma A.1, acyclic case**: if the parity vector
  is `1^q 0^{j−q}` and `3^q < 2^j`, then `T^j(n) ≤ n`. This excludes `T^j(n) = n + d` with
  `d ≥ 1`, which is the elementary part of the proof of Lemma A.1; the circuit case
  `T^j(n) = n`, which the paper settles by citing transcendence results, is not covered.
* `two_pow_le_of_le_iterate` — the product identity in the proof of **Rozier–Terracol,
  Theorem 4.2**, in inequality form: if `T^j(n) ≥ n` then `2^j ≤ 3^q ∏ (1 + 1/(3 m))`, the
  product over the odd iterates `m`.
* `harmonic_mean_le` — **Rozier–Terracol, Corollaries 4.3–4.4**: for a *paradoxical* orbit
  segment (`T^j(n) ≥ n` although `3^q < 2^j`), the harmonic mean `h = q / S` of its odd
  iterates, `S = Σ 1/m`, satisfies `h ≤ 1 / (2^{j/q} − 3)`. This is the bound derived from
  Corollary 4.3 at the start of the proof of Corollary 4.4; the paper then weakens `j/q` to
  `r = j / ⌊j log 2 / log 3⌋`. No condition `n > 2` is needed here.

Reference: O. Rozier, C. Terracol, *Paradoxical behavior in Collatz sequences*,
arXiv:2502.00948v5, Discrete Math. 349 (2026) 115167; R. Terras, *A stopping time problem on the positive integers*,
Acta Arith. 30 (1976).
-/

@[expose] public section

namespace Collatz

/-- The shortcut Collatz (Terras) map: `T(n) = n/2` if `n` is even, `(3n+1)/2` if `n` is odd. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `oddCount k n` is the number of odd iterates among `T^0(n), …, T^{k-1}(n)`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k n + if (T^[k] n) % 2 = 0 then 0 else 1

/-- The Rozier–Terracol remainder `E_j(n) = T^j(n) − (3^q / 2^j) n` with `q = oddCount j n`. -/
noncomputable def E (j n : ℕ) : ℝ := (T^[j] n : ℝ) - (3 : ℝ) ^ (oddCount j n) / 2 ^ j * n

namespace Palomar

open Finset

/-- **Terras (1976).** `n` and `m` have the same parities during the first `k` steps of `T`
iff `n ≡ m [MOD 2^k]`. -/
theorem parity_iff_modEq (k n m : ℕ) :
    (∀ i < k, (T^[i] n) % 2 = (T^[i] m) % 2) ↔ n ≡ m [MOD 2 ^ k] := by
  sorry

/-- Exact affine periodicity: `T^j(n + 2^j t) = T^j(n) + 3^q t`, and the number `q` of odd
steps does not change. -/
theorem iterate_add_two_pow (j n t : ℕ) :
    T^[j] (n + 2 ^ j * t) = T^[j] n + 3 ^ (oddCount j n) * t ∧
      oddCount j (n + 2 ^ j * t) = oddCount j n := by
  sorry

/-- **Rozier–Terracol, Lemma 2.5.** `Σ_{n < 2^j} E_j(n) = j · 2^j / 4`. -/
theorem sum_remainder (j : ℕ) : ∑ n ∈ range (2 ^ j), E j n = j * 2 ^ j / 4 := by
  sorry

/-- **Rozier–Terracol, Theorem 2.4.** `(3^q − 2^q)/2^j ≤ E_j(n) ≤ (3^q − 2^q)/2^q`. -/
theorem remainder_bounds (j n : ℕ) :
    ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ j ≤ E j n ∧
      E j n ≤ ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ (oddCount j n) := by
  sorry

/-- **Rozier–Terracol, Lemma A.1, acyclic case**: if the first `q` iterates are odd, the next
`j − q` are even, and `3^q < 2^j`, then `T^j(n) ≤ n`. -/
theorem le_of_ones_then_zeros (q j n : ℕ) (hqj : q ≤ j)
    (hodd : ∀ i < q, (T^[i] n) % 2 ≠ 0) (heven : ∀ i, q ≤ i → i < j → (T^[i] n) % 2 = 0)
    (hC : (3 : ℝ) ^ q < 2 ^ j) : T^[j] n ≤ n := by
  sorry

/-- **Rozier–Terracol, proof of Theorem 4.2.** If `T^j(n) ≥ n`, then
`2^j ≤ 3^q ∏_{k < j, T^k(n) odd} (1 + 1/(3 T^k(n)))`. -/
theorem two_pow_le_of_le_iterate (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n) :
    (2 : ℝ) ^ j ≤ 3 ^ (oddCount j n) *
      ∏ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), (1 + 1 / (3 * (T^[k] n : ℝ))) := by
  sorry

/-- **Rozier–Terracol, Corollaries 4.3–4.4.** If `T^j(n) ≥ n` although `3^q < 2^j`
(a paradoxical segment) and `q ≥ 1`, then the harmonic mean `q / S` of the odd iterates,
`S = Σ_{k < j, T^k(n) odd} 1/T^k(n)`, satisfies `q / S ≤ 1 / (2^{j/q} − 3)`. -/
theorem harmonic_mean_le (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n)
    (hq : 0 < oddCount j n) (hC : (3 : ℝ) ^ (oddCount j n) < 2 ^ j) :
    (oddCount j n : ℝ) /
        (∑ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), 1 / (T^[k] n : ℝ)) ≤
      1 / ((2 : ℝ) ^ ((j : ℝ) / oddCount j n) - 3) := by
  sorry

end Palomar

end Collatz
