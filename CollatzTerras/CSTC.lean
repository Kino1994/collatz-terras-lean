/-
  Solved variants of Terras' coefficient stopping time conjecture, stated with the definitions
  of `FormalConjectures/Paper/CoefficientStoppingTimeConjecture.lean`
  (google-deepmind/formal-conjectures, PR #9204), copied verbatim below.

    · `coeff_stopping_time_le_stopping_time` : τ(n) ≤ σ(n) (Terras 1976)
    · `cstc_weak_of_ones_then_zeros`         : for a parity vector 1^q 0^{k−q} with 3^q < 2^k,
                                               T^k(n) ≤ n (Rozier–Terracol, Lemma A.1, d ≥ 1)
-/
module

public import CollatzTerras.Remainder

@[expose] public section

namespace CoefficientStoppingTimeConjecture

/-- The shortcut (accelerated) Collatz map. -/
def shortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of odd iterates among T^0(n), …, T^{k-1}(n). -/
def oddStepCount (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => shortcutCollatz^[i] n % 2 = 1)).card

/-- k is the coefficient stopping time τ(n). -/
def IsCoeffStoppingTime (n k : ℕ) : Prop :=
  1 ≤ k ∧ 3 ^ oddStepCount n k < 2 ^ k ∧
    ∀ j ∈ Finset.Ico 1 k, 2 ^ j ≤ 3 ^ oddStepCount n j

/-- k is the stopping time σ(n). -/
def IsStoppingTime (n k : ℕ) : Prop :=
  1 ≤ k ∧ shortcutCollatz^[k] n < n ∧
    ∀ j ∈ Finset.Ico 1 k, n ≤ shortcutCollatz^[j] n

lemma shortcutCollatz_eq : shortcutCollatz = Collatz.T := rfl

lemma oddStepCount_eq (n k : ℕ) : oddStepCount n k = Collatz.oddCount k n := by
  induction k with
  | zero => simp [oddStepCount, Collatz.oddCount]
  | succ k ih =>
    have e : oddStepCount n (k + 1) =
        oddStepCount n k + if Collatz.T^[k] n % 2 = 0 then 0 else 1 := by
      unfold oddStepCount
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : Collatz.T^[k] n % 2 = 0
      · have h1 : ¬ (shortcutCollatz^[k] n % 2 = 1) := by rw [shortcutCollatz_eq]; omega
        rw [ite_eq_right h1, ite_eq_left h, add_zero]
      · have h1 : shortcutCollatz^[k] n % 2 = 1 := by rw [shortcutCollatz_eq]; omega
        rw [ite_eq_left h1, ite_eq_right h, Finset.card_insert_of_notMem (by simp)]
    rw [e, ih]
    rfl

/-- **τ(n) ≤ σ(n).** If k is the stopping time of n, the coefficient stopping time exists and
    is at most k. -/
theorem coeff_stopping_time_le_stopping_time (n k : ℕ) (h : IsStoppingTime n k) :
    ∃ j ≤ k, IsCoeffStoppingTime n j := by
  obtain ⟨hk, hlt, -⟩ := h
  have hn : 0 < n := by omega
  have hC : 3 ^ oddStepCount n k < 2 ^ k := by
    obtain ⟨ρ, hρ⟩ := Collatz.affine_formula k n
    rw [← shortcutCollatz_eq, ← oddStepCount_eq] at hρ
    have h1 : 2 ^ k * shortcutCollatz^[k] n < 2 ^ k * n :=
      Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : 3 ^ oddStepCount n k * n < 2 ^ k * n := by omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hex : ∃ j, 1 ≤ j ∧ 3 ^ oddStepCount n j < 2 ^ j := ⟨k, hk, hC⟩
  classical
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hk, hC⟩, (Nat.find_spec hex).1,
    (Nat.find_spec hex).2, fun j hj => ?_⟩
  rw [Finset.mem_Ico] at hj
  have := Nat.find_min hex hj.2
  push Not at this
  exact this hj.1

/-- **Rozier–Terracol, Lemma A.1 (case d ≥ 1).** If the first k parities of n are q odd steps
    followed by k − q even steps and 3^q < 2^k, then T^k(n) ≤ n. -/
theorem cstc_weak_of_ones_then_zeros (n q k : ℕ) (hqk : q ≤ k)
    (hodd : ∀ i < q, shortcutCollatz^[i] n % 2 = 1)
    (heven : ∀ i, q ≤ i → i < k → shortcutCollatz^[i] n % 2 = 0)
    (hC : 3 ^ q < 2 ^ k) : shortcutCollatz^[k] n ≤ n :=
  Collatz.rt_lemmaA1 q k n hqk (fun i hi => by have := hodd i hi; rw [shortcutCollatz_eq] at this; omega) heven
    (by exact_mod_cast hC)

end CoefficientStoppingTimeConjecture
