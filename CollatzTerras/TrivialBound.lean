/-
  Trivial bound for the envelope:  Z_k ≤ k / (3·(2^{δ_k} − 1)),  δ_k = ⌈kα⌉ − kα.
  To first order this is the bound H(j) of Rozier–Terracol (Cor. 4.4, Eliahou's method).
-/
module

public import CollatzTerras.Basic

@[expose] public section

namespace Collatz

lemma delta_pos (k : ℕ) (hk : 0 < k) : 0 < ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α := by
  have hle : (k : ℝ) * α ≤ ⌈(k : ℝ) * α⌉ := Int.le_ceil _
  exact sub_pos.mpr (lt_of_le_of_ne hle (mul_logb_ne_int k hk _))

theorem Z_le_trivial (k : ℕ) (hk : 0 < k) :
    Z k ≤ (k : ℝ) / (3 * ((2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) - 1)) := by
  have hden : 0 < 3 * ((2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) - 1) := by
    have : 1 < (2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) :=
      Real.one_lt_rpow (by norm_num) (delta_pos k hk)
    linarith
  have hsum : ∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(Int.fract (i * α))) ≤ k := by
    calc ∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(Int.fract (i * α)))
        ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (Int.fract_nonneg _))
      _ = k := by simp
  unfold Z
  exact div_le_div_of_nonneg_right hsum hden.le

/-- Form used for lower bounds: if n ≥ N0 lies below the envelope at a first crossing at step k,
    then N0 ≤ k / (3(2^{δ_k} − 1)). (The hypothesis `hn` comes from `threshold_le_Z`.) -/
theorem N0_le_trivial (k : ℕ) (hk : 0 < k) (N0 n : ℝ) (hN0 : N0 ≤ n) (hn : n ≤ Z k) :
    N0 ≤ (k : ℝ) / (3 * ((2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) - 1)) :=
  hN0.trans (hn.trans (Z_le_trivial k hk))

end Collatz
