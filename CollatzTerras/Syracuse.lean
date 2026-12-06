/-
  The Syracuse map on ℕ and the bound without a parity-code hypothesis.

    U(n) = (3n + 1) / 2^{ν₂(3n+1)}
    a_i(n) = ν₂(3·U^i(n) + 1),   A_k(n) = Σ_{i<k} a_i(n)
    2^{A_k} · U^k(n) = 3^k · n + B_k,   B_k = Σ_{i<k} 2^{A_i} 3^k / 3^{i+1}

  Main statement: if n ≥ 2^71, the coefficient 3^k/2^{A_k} of the Syracuse orbit of n drops
  below 1 for the first time at step k, and U^k(n) ≥ n, then k ≥ 72 057 431 991.
  The hypothesis n ≥ 2^71 is an explicit assumption (Barina's computational verification of
  the Collatz conjecture below 2^71); it is not proved here.
-/
module

public import CollatzTerras.Certificate

@[expose] public section

namespace Collatz

open Finset

/-- Syracuse map (accelerated): divides 3n+1 by its largest power of 2. -/
def U (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ (padicValNat 2 (3 * n + 1))

/-- 2-adic valuation at step i of the orbit. -/
def aSyr (i n : ℕ) : ℕ := padicValNat 2 (3 * U^[i] n + 1)

/-- Partial sum A_k. -/
def Asyr (k n : ℕ) : ℕ := ∑ i ∈ range k, aSyr i n

lemma two_pow_mul_U (m : ℕ) : 2 ^ (padicValNat 2 (3 * m + 1)) * U m = 3 * m + 1 := by
  unfold U
  rw [mul_comm]
  exact Nat.div_mul_cancel (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (3 * m + 1))

/-- **Syracuse formula.** 2^{A_k} U^k(n) = 3^k n + B_k. -/
theorem syracuse_formula (k n : ℕ) :
    (2 : ℝ) ^ (Asyr k n) * (U^[k] n : ℝ) =
      3 ^ k * n + ∑ i ∈ range k, (2 : ℝ) ^ (Asyr i n) * 3 ^ k / 3 ^ (i + 1) := by
  induction k with
  | zero => simp [Asyr]
  | succ k ih =>
    have hstep : (2 : ℝ) ^ (aSyr k n) * (U (U^[k] n) : ℝ) = 3 * (U^[k] n : ℝ) + 1 := by
      have := two_pow_mul_U (U^[k] n)
      unfold aSyr
      exact_mod_cast this
    have hA : Asyr (k + 1) n = Asyr k n + aSyr k n := by simp [Asyr, sum_range_succ]
    rw [Function.iterate_succ_apply', hA, pow_add, mul_assoc, hstep, sum_range_succ]
    have hB : ∑ i ∈ range k, (2 : ℝ) ^ (Asyr i n) * 3 ^ (k + 1) / 3 ^ (i + 1) =
        3 * ∑ i ∈ range k, (2 : ℝ) ^ (Asyr i n) * 3 ^ k / 3 ^ (i + 1) := by
      rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); rw [pow_succ]; ring
    rw [hB]
    have h3 : (3 : ℝ) ^ (k + 1) / 3 ^ (k + 1) = 1 := div_self (by positivity)
    calc (2 : ℝ) ^ Asyr k n * (3 * (U^[k] n : ℝ) + 1)
        = 3 * ((2 : ℝ) ^ Asyr k n * U^[k] n) + 2 ^ Asyr k n := by ring
      _ = 3 * (3 ^ k * n + ∑ i ∈ range k, (2 : ℝ) ^ Asyr i n * 3 ^ k / 3 ^ (i + 1)) +
            2 ^ Asyr k n := by rw [ih]
      _ = 3 ^ (k + 1) * n + (3 * ∑ i ∈ range k, (2 : ℝ) ^ Asyr i n * 3 ^ k / 3 ^ (i + 1) +
            2 ^ Asyr k n * 3 ^ (k + 1) / 3 ^ (k + 1)) := by
          rw [mul_div_assoc, h3]; ring

/-- **Syracuse form.** Let n ≥ 2^71. If the coefficient 3^k/2^{A_k} of the Syracuse orbit of n
    first drops below 1 at step k (A_i < iα for 0 < i < k and A_k > kα) and the orbit has not
    gone below n at that step (U^k(n) ≥ n), then k ≥ 72 057 431 991. -/
theorem syracuse_bound (n k : ℕ) (hk : 0 < k) (hN : 2 ^ 71 ≤ n)
    (hpre : ∀ i, 0 < i → i < k → (Asyr i n : ℝ) < i * α)
    (hcross : (k : ℝ) * α < Asyr k n)
    (hno : n ≤ U^[k] n) : 72057431991 ≤ k := by
  have hlt : (3 : ℝ) ^ k < 2 ^ Asyr k n := by
    rw [← two_rpow_mul_α, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hcross
  have hform := syracuse_formula k n
  set B := ∑ i ∈ range k, (2 : ℝ) ^ (Asyr i n) * 3 ^ k / 3 ^ (i + 1)
  have hn : (n : ℝ) ≤ B / (2 ^ Asyr k n - 3 ^ k) := by
    rw [le_div_iff₀ (by linarith)]
    have hno' : (n : ℝ) ≤ U^[k] n := by exact_mod_cast hno
    have : (2 : ℝ) ^ Asyr k n * n ≤ 2 ^ Asyr k n * U^[k] n :=
      mul_le_mul_of_nonneg_left hno' (by positivity)
    nlinarith
  exact minimal_counterexample_bound k hk (fun i => Asyr i n) (by simp [Asyr]) hpre hcross n
    (by exact_mod_cast hN) hn

end Collatz
