module

public import CollatzTerras

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem is a thin wrapper around the development in `CollatzTerras/`, which defines
`Collatz.T`, `Collatz.oddCount` and `Collatz.E` exactly as in `Challenge.lean`.
-/

@[expose] public section

namespace Collatz

namespace Palomar

open Finset

theorem parity_iff_modEq (k n m : ℕ) :
    (∀ i < k, (T^[i] n) % 2 = (T^[i] m) % 2) ↔ n ≡ m [MOD 2 ^ k] :=
  terras_modEq k n m

theorem iterate_add_two_pow (j n t : ℕ) :
    T^[j] (n + 2 ^ j * t) = T^[j] n + 3 ^ (oddCount j n) * t ∧
      oddCount j (n + 2 ^ j * t) = oddCount j n :=
  iterate_T_add j n t

theorem sum_remainder (j : ℕ) : ∑ n ∈ range (2 ^ j), E j n = j * 2 ^ j / 4 :=
  rt_lemma25 j

theorem remainder_bounds (j n : ℕ) :
    ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ j ≤ E j n ∧
      E j n ≤ ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ (oddCount j n) :=
  rt_thm24 j n

theorem le_of_ones_then_zeros (q j n : ℕ) (hqj : q ≤ j)
    (hodd : ∀ i < q, (T^[i] n) % 2 ≠ 0) (heven : ∀ i, q ≤ i → i < j → (T^[i] n) % 2 = 0)
    (hC : (3 : ℝ) ^ q < 2 ^ j) : T^[j] n ≤ n :=
  rt_lemmaA1 q j n hqj hodd heven hC

theorem two_pow_le_of_le_iterate (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n) :
    (2 : ℝ) ^ j ≤ 3 ^ (oddCount j n) *
      ∏ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), (1 + 1 / (3 * (T^[k] n : ℝ))) :=
  rt_dynamic_inequality j n hn hpar

theorem harmonic_mean_le (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n)
    (hq : 0 < oddCount j n) (hC : (3 : ℝ) ^ (oddCount j n) < 2 ^ j) :
    (oddCount j n : ℝ) /
        (∑ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), 1 / (T^[k] n : ℝ)) ≤
      1 / ((2 : ℝ) ^ ((j : ℝ) / oddCount j n) - 3) := by
  set s := (range j).filter (fun k => (T^[k] n) % 2 ≠ 0)
  have hcard : s.card = oddCount j n := card_filter_odd j n
  have hs : s.Nonempty := by rw [← card_pos, hcard]; exact hq
  have hS : 0 < ∑ k ∈ s, 1 / (T^[k] n : ℝ) :=
    sum_pos (fun k _ => by have := iterate_T_pos k n hn; positivity) hs
  exact rt_cor44 (oddCount j n) j hq _ hS hC (rt_cor43_orbit j n hn hpar hq)

end Palomar

end Collatz
