/-
  Formal certificate of the bound k ≥ 72 057 431 991 (with N0 = 2^71).

  Idea (Stern–Brocot / Farey): a/b = 103768467013/65470613321 and
  c/d = 10439860591/6586818670 are Farey neighbours (c·b − a·d = 1), with
      a/b < α  and  α + 1/(3·2^71·ln 2) < c/d,      b + d = 72 057 431 991.
  Every fraction p/k strictly between two Farey neighbours has k ≥ b + d.

  The two inequalities involving α = log₂3 use rational bounds on log 2 and log 3 to ~10⁻²⁴,
  from the series of log(1 − x) with remainder (`Real.abs_log_sub_add_sum_range_le`),
  with x = 1/2 (80 terms) and x = 1/4 (40 terms).
-/
module

public import CollatzTerras.TrivialBound
public import CollatzTerras.Identity

@[expose] public section

namespace Collatz

open Finset

lemma log2_bounds :
    (0.693147180559945309417231284187 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232938549 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num) 80
  have hl : Real.log (1 - 1 / 2 : ℝ) = - Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma log3_bounds :
    (1.098612288668109691395243293325 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395247153504 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 40
  have hl : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [hl] at h
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  obtain ⟨l2, u2⟩ := log2_bounds
  constructor <;> linarith [h.1, h.2]

/-- Farey neighbours: if a/b < p/k < c/d with c·b − a·d = 1, then k ≥ b + d. -/
lemma farey_between (a b c d p k : ℤ) (hb : 0 < b) (hd : 0 < d) (_hk : 0 < k)
    (hdet : c * b - a * d = 1) (h1 : a * k < p * b) (h2 : p * d < c * k) : b + d ≤ k := by
  have e1 : 1 ≤ p * b - a * k := by omega
  have e2 : 1 ≤ c * k - p * d := by omega
  have : k = b * (c * k - p * d) + d * (p * b - a * k) := by linear_combination (-k) * hdet
  nlinarith

/-- **Certificate.** If k·α < p ≤ k·(α + 1/(3·2^71·ln 2)), then k ≥ 72 057 431 991. -/
theorem no_smaller_fraction (k p : ℕ) (hk : 0 < k)
    (h1 : (k : ℝ) * α < p) (h2 : (p : ℝ) ≤ k * (α + 1 / (3 * 2 ^ 71 * Real.log 2))) :
    72057431991 ≤ k := by
  obtain ⟨l2, u2⟩ := log2_bounds
  obtain ⟨l3, u3⟩ := log3_bounds
  have hl2 : 0 < Real.log 2 := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hα : α = Real.log 3 / Real.log 2 := rfl
  -- a/b < α:  a·log 2 < b·log 3
  have hA : (103768467013 : ℝ) * Real.log 2 < 65470613321 * Real.log 3 := by nlinarith
  -- d·(log 3 + 1/(3·2^71)) < c·log 2
  have hC : (6586818670 : ℝ) * (Real.log 3 + 1 / (3 * 2 ^ 71)) < 10439860591 * Real.log 2 := by
    nlinarith
  -- from h1: a·k < p·b
  have i1 : (103768467013 : ℝ) * k < p * 65470613321 := by
    have : (k : ℝ) * Real.log 3 < p * Real.log 2 := by
      rw [hα, mul_div_assoc', div_lt_iff₀ hl2] at h1; linarith
    nlinarith
  -- from h2: p·d < c·k
  have i2 : (p : ℝ) * 6586818670 < 10439860591 * k := by
    have hα' : α + 1 / (3 * 2 ^ 71 * Real.log 2) = (Real.log 3 + 1 / (3 * 2 ^ 71)) / Real.log 2 := by
      rw [hα]; field_simp
    rw [hα', mul_div_assoc', le_div_iff₀ hl2] at h2
    nlinarith
  have := farey_between 103768467013 65470613321 10439860591 6586818670 p k
    (by norm_num) (by norm_num) (by exact_mod_cast hk) (by norm_num)
    (by exact_mod_cast i1) (by exact_mod_cast i2)
  omega

/-- **Bound for a minimal counterexample.** Let a Syracuse parity code first cross at odd step k
    (A_i < iα for 0 < i < k, A_k > kα) and let n ≥ 2^71 with n ≤ B_k/(2^{A_k} − 3^k), i.e.
    U^k(n) ≥ n (no descent). Then k ≥ 72 057 431 991. -/
theorem minimal_counterexample_bound (k : ℕ) (hk : 0 < k) (A : ℕ → ℕ) (hA0 : A 0 = 0)
    (hpre : ∀ i, 0 < i → i < k → (A i : ℝ) < i * α) (hcross : (k : ℝ) * α < A k)
    (n : ℝ) (hN : (2 : ℝ) ^ 71 ≤ n)
    (hn : n ≤ (∑ i ∈ Finset.range k, (2 : ℝ) ^ A i * 3 ^ k / 3 ^ (i + 1)) / (2 ^ A k - 3 ^ k)) :
    72057431991 ≤ k := by
  set δ := ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α with hδdef
  have hδ : 0 < δ := delta_pos k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : (0 : ℝ) < 2 ^ 71 := by positivity
  -- n ≤ Z_k ≤ k/(3(2^δ − 1))
  have h1 := N0_le_trivial k hk _ n hN ((hn.trans (threshold_le_Z k hk A hA0 hpre hcross)))
  have hden : 0 < (2 : ℝ) ^ δ - 1 := by have := Real.one_lt_rpow (x := (2 : ℝ)) (by norm_num) hδ; linarith
  rw [le_div_iff₀ (by positivity)] at h1
  -- 2^δ ≤ 1 + k/(3·2^71)
  have h2 : (2 : ℝ) ^ δ ≤ 1 + k / (3 * 2 ^ 71) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith
  -- δ ≤ (k/(3·2^71))/ln 2
  have h3 : δ ≤ (k / (3 * 2 ^ 71)) / Real.log 2 := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    refine this.trans ?_
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ hl2.le
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (k : ℝ) / (3 * 2 ^ 71) by positivity)
    linarith
  -- p = ⌈kα⌉
  have hceil_pos : 0 < ⌈(k : ℝ) * α⌉ := by
    have : (0 : ℝ) < k * α := mul_pos hk' α_pos
    exact Int.ceil_pos.mpr this
  set p := (⌈(k : ℝ) * α⌉).toNat with hp
  have hpcast : (p : ℝ) = ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) := by
    rw [hp]; exact_mod_cast Int.toNat_of_nonneg hceil_pos.le
  apply no_smaller_fraction k p hk
  · rw [hpcast]; linarith
  · rw [hpcast]
    have : ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) = k * α + δ := by rw [hδdef]; ring
    rw [this]
    have e : (k : ℝ) * (α + 1 / (3 * 2 ^ 71 * Real.log 2)) = k * α + (k / (3 * 2 ^ 71)) / Real.log 2 := by
      field_simp
    rw [e]; linarith

end Collatz
