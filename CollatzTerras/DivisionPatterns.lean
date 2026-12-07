/-
  Restrictions on attempts to obtain divergent Collatz trajectories by repeating
  a fixed expanding block. All bounds below concern exact integer trajectories.
  They do not exclude nonperiodic divergent trajectories.
-/
module

public import CollatzTerras.Syracuse

@[expose] public section

namespace Collatz

/-- A fixed block has affine form D*x_next = C*x + R.
For C >= D, its shifted value y=(C-D)*x+R satisfies D*y_next=C*y. -/
lemma expanding_block_shift (C D R x y : ℕ) (hCD : D ≤ C)
    (h : D * y = C * x + R) :
    D * ((C - D) * y + R) = C * ((C - D) * x + R) := by
  have hd := Nat.sub_add_cancel hCD
  calc
    D * ((C - D) * y + R) = (C - D) * (D * y) + D * R := by ring
    _ = (C - D) * (C * x + R) + D * R := by rw [h]
    _ = C * ((C - D) * x) + ((C - D) + D) * R := by ring
    _ = C * ((C - D) * x + R) := by rw [hd]; ring

/-- Exact invariant after k repetitions of a fixed expanding affine block. -/
theorem expanding_block_identity (C D R k : ℕ) (x : ℕ → ℕ) (hCD : D ≤ C)
    (h : ∀ i < k, D * x (i + 1) = C * x i + R) :
    D ^ k * ((C - D) * x k + R) = C ^ k * ((C - D) * x 0 + R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hs := expanding_block_shift C D R (x k) (x (k + 1)) hCD (h k (by omega))
    calc
      D ^ (k + 1) * ((C - D) * x (k + 1) + R) =
          D ^ k * (D * ((C - D) * x (k + 1) + R)) := by ring
      _ = C * (D ^ k * ((C - D) * x k + R)) := by rw [hs]; ring
      _ = C ^ (k + 1) * ((C - D) * x 0 + R) := by rw [hp]; ring

/-- Integrality forces an exponentially increasing divisor of the fixed initial value. -/
theorem expanding_block_divisibility (C D R k : ℕ) (x : ℕ → ℕ)
    (hCD : D ≤ C) (hcop : D.Coprime C)
    (h : ∀ i < k, D * x (i + 1) = C * x i + R) :
    D ^ k ∣ (C - D) * x 0 + R := by
  apply (hcop.pow k k).dvd_of_dvd_mul_left
  rw [← expanding_block_identity C D R k x hCD h]
  exact Nat.dvd_mul_right _ _

/-- Quantitative limit on the length of a repeated expanding block. -/
theorem expanding_block_length_bound (C D R k : ℕ) (x : ℕ → ℕ)
    (hCD : D ≤ C) (hcop : D.Coprime C) (hR : 0 < R)
    (h : ∀ i < k, D * x (i + 1) = C * x i + R) :
    D ^ k ≤ (C - D) * x 0 + R :=
  Nat.le_of_dvd (by omega) (expanding_block_divisibility C D R k x hCD hcop h)

/-- A fixed expanding block with nontrivial denominator cannot repeat forever
on natural numbers. This also applies to an eventual tail, by shifting x. -/
theorem no_infinite_expanding_block (C D R : ℕ) (x : ℕ → ℕ)
    (hD : 1 < D) (hCD : D ≤ C) (hcop : D.Coprime C) (hR : 0 < R) :
    ¬ (∀ i, D * x (i + 1) = C * x i + R) := by
  intro h
  let k := (C - D) * x 0 + R
  have hb := expanding_block_length_bound C D R k x hCD hcop hR (fun i _ => h i)
  have ht : k < D ^ k := Nat.lt_pow_self hD
  omega

/-- Repeated Collatz blocks have C=3^m, D=2^a, hence coprime coefficients. -/
theorem no_infinite_expanding_collatz_block (m a R : ℕ) (x : ℕ → ℕ)
    (ha : 0 < a) (hexpand : 2 ^ a ≤ 3 ^ m) (hR : 0 < R) :
    ¬ (∀ i, 2 ^ a * x (i + 1) = 3 ^ m * x i + R) := by
  apply no_infinite_expanding_block (3 ^ m) (2 ^ a) R x
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ a by omega)
    norm_num at this ⊢
    omega
  · exact hexpand
  · exact Nat.Coprime.pow a m (by decide : Nat.Coprime 2 3)
  · exact hR

/-- If every odd-to-odd transition uses one halving, the initial value must
be at least 2^k-1 to sustain k transitions. -/
theorem one_halving_length_bound (k : ℕ) (x : ℕ → ℕ)
    (h : ∀ i < k, 2 * x (i + 1) = 3 * x i + 1) :
    2 ^ k ≤ x 0 + 1 := by
  simpa using expanding_block_length_bound 3 2 1 k x (by omega) (by decide) (by omega) h

/-- The pattern one halving, then two halvings has block equation 8*y=9*x+5. -/
lemma one_two_halvings_block (x y z : ℕ)
    (h1 : 2 * y = 3 * x + 1) (h2 : 4 * z = 3 * y + 1) :
    8 * z = 9 * x + 5 := by omega

/-- Even allowing alternating one/two halvings cannot sustain unlimited expansion. -/
theorem one_two_halvings_length_bound (k : ℕ) (x : ℕ → ℕ)
    (h1 : ∀ i < k, 2 * x (2 * i + 1) = 3 * x (2 * i) + 1)
    (h2 : ∀ i < k, 4 * x (2 * i + 2) = 3 * x (2 * i + 1) + 1) :
    8 ^ k ≤ x 0 + 5 := by
  have hb := expanding_block_length_bound 9 8 5 k (fun i => x (2 * i))
    (by omega) (by decide) (by omega) (fun i hi => by
      simpa [Nat.mul_add] using one_two_halvings_block _ _ _ (h1 i hi) (h2 i hi))
  simpa using hb

/-- Exact step equation for the actual Syracuse orbit and its actual valuations. -/
lemma syracuse_step_equation (i n : ℕ) :
    2 ^ aSyr i n * U^[i + 1] n = 3 * U^[i] n + 1 := by
  rw [Function.iterate_succ_apply']
  exact two_pow_mul_U (U^[i] n)

/-- The alternating-pattern bound applies to the actual division counts, not
freely chosen exponents. -/
theorem syracuse_one_two_length_bound (n k : ℕ)
    (h : ∀ i < k, aSyr (2 * i) n = 1 ∧ aSyr (2 * i + 1) n = 2) :
    8 ^ k ≤ n + 5 := by
  apply one_two_halvings_length_bound k (fun i => U^[i] n)
  · intro i hi
    have hs := syracuse_step_equation (2 * i) n
    simpa [(h i hi).1] using hs
  · intro i hi
    have hs := syracuse_step_equation (2 * i + 1) n
    simpa [(h i hi).2, Nat.add_assoc] using hs

/-- No positive odd orbit (indeed no natural seed) can realize 1,2,1,2,... forever. -/
theorem syracuse_not_forever_one_two (n : ℕ) :
    ¬ (∀ i, aSyr (2 * i) n = 1 ∧ aSyr (2 * i + 1) n = 2) := by
  intro h
  have hb := syracuse_one_two_length_bound n (n + 5) (fun i _ => h i)
  have ht : n + 5 < 8 ^ (n + 5) := Nat.lt_pow_self (by omega)
  omega

/-- A concrete sufficient criterion for unbounded Syracuse iterates. Its hypothesis
is not established for any positive seed by this module. -/
theorem syracuse_unbounded_of_coefficient_growth (n : ℕ)
    (h : ∀ B : ℕ, ∃ k : ℕ,
      (2 : ℝ) ^ Asyr k n * B < (3 : ℝ) ^ k * n) :
    ∀ B : ℕ, ∃ k : ℕ, B < U^[k] n := by
  intro B
  obtain ⟨k, hk⟩ := h B
  refine ⟨k, ?_⟩
  have hf := syracuse_formula k n
  have hr : 0 ≤ ∑ i ∈ Finset.range k,
      (2 : ℝ) ^ Asyr i n * 3 ^ k / 3 ^ (i + 1) := by positivity
  have hp : (0 : ℝ) < 2 ^ Asyr k n := by positivity
  have hb : (B : ℝ) < U^[k] n := by nlinarith
  exact_mod_cast hb

/-- An eventual exponential gap gives divergence, not just an unbounded subsequence. -/
theorem syracuse_diverges_of_exponential_gap (n K₀ : ℕ) (q : ℝ) (hq : 1 < q)
    (h : ∀ k, K₀ ≤ k → (2 : ℝ) ^ Asyr k n * q ^ k ≤ (3 : ℝ) ^ k * n) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → B < U^[k] n := by
  intro B
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (B : ℝ) hq
  refine ⟨max K₀ J, ?_⟩
  intro k hk
  have hK₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hJk : J ≤ k := (le_max_right _ _).trans hk
  have hqk : (B : ℝ) < q ^ k := hJ.trans_le (pow_le_pow_right₀ hq.le hJk)
  have hf := syracuse_formula k n
  have hr : 0 ≤ ∑ i ∈ Finset.range k,
      (2 : ℝ) ^ Asyr i n * 3 ^ k / 3 ^ (i + 1) := by positivity
  have hp : (0 : ℝ) < 2 ^ Asyr k n := by positivity
  have hh := h k hK₀
  have hb : (B : ℝ) < U^[k] n := by nlinarith
  exact_mod_cast hb

/-- The proposed average-division criterion, stated with the actual orbit valuations.
The hypothesis must hold for one fixed positive seed at every sufficiently large k. -/
theorem syracuse_diverges_of_average_gap (n K₀ : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ k, K₀ ≤ k → (Asyr k n : ℝ) ≤ (α - ε) * k) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → B < U^[k] n := by
  apply syracuse_diverges_of_exponential_gap n K₀ ((2 : ℝ) ^ ε)
    (Real.one_lt_rpow (by norm_num) hε)
  intro k hk
  have he : (Asyr k n : ℝ) + ε * k ≤ (k : ℝ) * α := by
    have := h k hk
    nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    (2 : ℝ) ^ Asyr k n * ((2 : ℝ) ^ ε) ^ k =
        (2 : ℝ) ^ ((Asyr k n : ℝ) + ε * k) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((k : ℝ) * α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = (3 : ℝ) ^ k := two_rpow_mul_α k
    _ ≤ (3 : ℝ) ^ k * n := by nlinarith [show (0 : ℝ) < 3 ^ k by positivity]

end Collatz
