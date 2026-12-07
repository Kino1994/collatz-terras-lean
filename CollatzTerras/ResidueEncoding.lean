/-
  Exact residual encoding for the shortcut map. Motivated by MathOverflow 504279:
  https://mathoverflow.net/questions/504279

  The source uses the standard map: its k-m halvings correspond to k-m shortcut
  steps. Here k always denotes shortcut steps, not standard-map steps.
  This module verifies the encoding, not the full row-generation algorithm.
-/
module

public import CollatzTerras.CSTC

@[expose] public section

namespace Collatz

/-- Integer residual in the affine orbit formula. -/
def residue : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if (T^[k] n) % 2 = 0 then residue k n
      else 3 * residue k n + 2 ^ k

/-- The residual recurrence computes the exact affine numerator. -/
theorem residue_formula (k n : ℕ) :
    2 ^ k * T^[k] n = 3 ^ oddCount k n * n + residue k n := by
  induction k with
  | zero => simp [oddCount, residue]
  | succ k ih =>
    have hstep := two_mul_T (T^[k] n)
    rw [Function.iterate_succ_apply']
    simp only [oddCount, residue]
    split_ifs at hstep ⊢ with h
    · calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = 3 ^ (oddCount k n + 0) * n + residue k n := by rw [hstep]; simpa using ih
    · calc
        2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = 3 * (2 ^ k * T^[k] n) + 2 ^ k := by rw [hstep]; ring
        _ = 3 ^ (oddCount k n + 1) * n + (3 * residue k n + 2 ^ k) := by rw [ih]; ring

lemma code_eq_of_samePar (k n s : ℕ) (h : samePar k n s) :
    oddCount k n = oddCount k s ∧ residue k n = residue k s := by
  induction k with
  | zero => simp [oddCount, residue]
  | succ k ih =>
    obtain ⟨hc, hr⟩ := ih (fun i hi => h i (by omega))
    have hp := h k (by omega)
    simp only [oddCount, residue, hc, hr, hp]
    trivial

/-- At fixed length, (odd count, residual) is a complete invariant of the residue class. -/
theorem residue_code_iff (k n s : ℕ) :
    (oddCount k n = oddCount k s ∧ residue k n = residue k s) ↔
      n ≡ s [MOD 2 ^ k] := by
  constructor
  · rintro ⟨hc, hr⟩
    have hn : 3 ^ oddCount k n * n + residue k n ≡ 0 [MOD 2 ^ k] := by
      rw [← residue_formula]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨T^[k] n, rfl⟩
    have hs : 3 ^ oddCount k s * s + residue k s ≡ 0 [MOD 2 ^ k] := by
      rw [← residue_formula]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨T^[k] s, rfl⟩
    rw [hc, hr] at hn
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_right (oddCount k s) (coprime_three_pow_two k))
      (Nat.ModEq.add_right_cancel' (residue k s) (hn.trans hs.symm))
  · intro h
    exact code_eq_of_samePar k n s ((terras_modEq k n s).mpr h)

/-- The residue-based code is injective on the canonical representatives. -/
theorem residue_code_injective (k : ℕ) :
    Function.Injective (fun n : Fin (2 ^ k) => (oddCount k n.val, residue k n.val)) := by
  intro n s h
  have hc := (residue_code_iff k n.val s.val).mp (Prod.mk.inj h)
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hc n.isLt s.isLt)

/-- Descent requires the full numerator inequality, not just 3^m < 2^k. -/
theorem descent_iff_residue (k n : ℕ) :
    T^[k] n < n ↔ 3 ^ oddCount k n * n + residue k n < 2 ^ k * n := by
  rw [← residue_formula]
  exact (Nat.mul_lt_mul_left (a := 2 ^ k) (by positivity)).symm

/-- An even tail leaves the integer residual unchanged. -/
lemma residue_even_tail (e t n : ℕ)
    (h : ∀ i, e ≤ i → i < e + t → (T^[i] n) % 2 = 0) :
    residue (e + t) n = residue e n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show e + (t + 1) = (e + t) + 1 by omega, residue,
      ite_eq_left (h (e + t) (by omega) (by omega))]
    exact ih (fun i hi hit => h i hi (by omega))

/-- The branch update used by the source algorithm: preserve the first e parities,
then replace an even tail by an odd step. The new residual is 3*r + 2^e. -/
theorem residue_branch_update (e t n s : ℕ)
    (hprefix : samePar e n s)
    (htail : ∀ i, e ≤ i → i < e + t → (T^[i] n) % 2 = 0)
    (hodd : (T^[e] s) % 2 ≠ 0) :
    residue (e + 1) s = 3 * residue (e + t) n + 2 ^ e := by
  rw [residue, ite_eq_right hodd, residue_even_tail e t n htail,
    (code_eq_of_samePar e n s hprefix).2]

/-- Once a representative descends, all larger representatives in its class descend. -/
theorem descent_add_period (k n t : ℕ) (h : T^[k] n < n) :
    T^[k] (n + 2 ^ k * t) < n + 2 ^ k * t := by
  have hf := residue_formula k n
  have hm := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 ^ k by positivity)
  have hc : 3 ^ oddCount k n < 2 ^ k :=
    Nat.lt_of_mul_lt_mul_right (show 3 ^ oddCount k n * n < 2 ^ k * n by omega)
  rw [(iterate_T_add k n t).1]
  exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right t hc.le)

/-- Coefficient contraction guarantees descent for sufficiently large representatives.
This does not assert descent for the least representative of the class. -/
theorem descent_eventually_in_class (k n t : ℕ)
    (hc : 3 ^ oddCount k n < 2 ^ k) (ht : T^[k] n < t) :
    T^[k] (n + 2 ^ k * t) < n + 2 ^ k * t := by
  rw [(iterate_T_add k n t).1]
  have hm := Nat.mul_le_mul_right t (show 3 ^ oddCount k n + 1 ≤ 2 ^ k by omega)
  nlinarith

/-- Omitting the odd count loses information, even at the same length. -/
theorem residue_alone_collision :
    residue 5 5 = residue 5 23 ∧ oddCount 5 5 ≠ oddCount 5 23 ∧
      ¬ (5 ≡ 23 [MOD 2 ^ 5]) := by
  decide +kernel

end Collatz

namespace CoefficientStoppingTimeConjecture

/-- At the first coefficient crossing, the missing condition for actual first descent
is exactly the residual inequality. Earlier descent is already excluded by the coefficients. -/
theorem stopping_iff_residue_at_coeff (n k : ℕ) (h : IsCoeffStoppingTime n k) :
    IsStoppingTime n k ↔
      3 ^ Collatz.oddCount k n * n + Collatz.residue k n < 2 ^ k * n := by
  constructor
  · intro hs
    exact (Collatz.descent_iff_residue k n).mp hs.2.1
  · intro hr
    refine ⟨h.1, (Collatz.descent_iff_residue k n).mpr hr, ?_⟩
    intro j hj
    have hc := h.2.2 j hj
    rw [oddStepCount_eq] at hc
    have hm := Nat.mul_le_mul_right n hc
    have hf := Collatz.residue_formula j n
    change n ≤ Collatz.T^[j] n
    exact Nat.le_of_mul_le_mul_left (c := 2 ^ j) (by omega) (by positivity)

end CoefficientStoppingTimeConjecture
