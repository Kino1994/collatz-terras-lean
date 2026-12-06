/-
  Identity linking the Collatz affine formula with the first-crossing envelope:
     B_k / (2^{A_k} − 3^k)  =  Σ_{i<k} 2^{D_i} / (3·(2^{D_k} − 1)),   D_i = A_i − i·log₂3,
  where B_k = Σ_{i<k} 3^{k−1−i} 2^{A_i} (written as 3^k/3^{i+1} to avoid subtraction in ℕ).
-/
module

public import CollatzTerras.Basic

@[expose] public section

namespace Collatz

lemma two_rpow_mul_α (i : ℕ) : (2 : ℝ) ^ ((i : ℝ) * α) = 3 ^ i := by
  rw [mul_comm, Real.rpow_mul (by norm_num), α, Real.rpow_logb (by norm_num) (by norm_num)
    (by norm_num), Real.rpow_natCast]

lemma two_rpow_D (a i : ℕ) : (2 : ℝ) ^ ((a : ℝ) - i * α) = 2 ^ a / 3 ^ i := by
  rw [Real.rpow_sub (by norm_num), two_rpow_mul_α, Real.rpow_natCast]

theorem z_eq (k : ℕ) (A : ℕ → ℕ) (hlt : (3 : ℝ) ^ k < 2 ^ A k) :
    (∑ i ∈ Finset.range k, (2 : ℝ) ^ A i * 3 ^ k / 3 ^ (i + 1)) / (2 ^ A k - 3 ^ k) =
      (∑ i ∈ Finset.range k, (2 : ℝ) ^ ((A i : ℝ) - i * α)) /
        (3 * ((2 : ℝ) ^ ((A k : ℝ) - k * α) - 1)) := by
  simp only [two_rpow_D]
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have hd : (2 : ℝ) ^ A k - 3 ^ k ≠ 0 := by linarith
  have hd' : (2 : ℝ) ^ A k / 3 ^ k - 1 ≠ 0 := by
    rw [div_sub_one h3.ne']; exact div_ne_zero hd h3.ne'
  rw [div_eq_div_iff hd (mul_ne_zero (by norm_num) hd')]
  rw [Finset.sum_mul]
  rw [div_sub_one h3.ne']
  have : ∀ i ∈ Finset.range k,
      (2 : ℝ) ^ A i * 3 ^ k / 3 ^ (i + 1) * (3 * ((2 ^ A k - 3 ^ k) / 3 ^ k)) =
        2 ^ A i / 3 ^ i * (2 ^ A k - 3 ^ k) := by
    intro i _
    field_simp
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]

/-- **Envelope, Collatz form.** For a Syracuse parity code whose coefficient first drops below 1
    at step k, the threshold z = B_k/(2^{A_k} − 3^k) (U^k(n) ≥ n ⇔ n ≤ z) is at most Z_k. -/
theorem threshold_le_Z (k : ℕ) (hk : 0 < k) (A : ℕ → ℕ) (hA0 : A 0 = 0)
    (hpre : ∀ i, 0 < i → i < k → (A i : ℝ) < i * α)
    (hcross : (k : ℝ) * α < A k) :
    (∑ i ∈ Finset.range k, (2 : ℝ) ^ A i * 3 ^ k / 3 ^ (i + 1)) / (2 ^ A k - 3 ^ k) ≤ Z k := by
  have hlt : (3 : ℝ) ^ k < 2 ^ A k := by
    rw [← two_rpow_mul_α, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hcross
  rw [z_eq k A hlt]
  exact_mod_cast first_crossing_envelope k hk (fun i => (A i : ℤ)) (by simp [hA0])
    (fun i h1 h2 => by exact_mod_cast hpre i h1 h2) (by exact_mod_cast hcross)

end Collatz
