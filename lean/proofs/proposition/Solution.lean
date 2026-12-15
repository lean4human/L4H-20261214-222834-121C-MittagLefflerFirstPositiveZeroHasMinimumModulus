import Target

/-!
The claim fails at `α = 3/2`. Write `g t = ∑ t ^ n / Γ(3n/2 - 1/2)`, so that the function of the
target at a real point `x` is `g (-x)`. The first coefficient `1/Γ(-1/2)` lies in `(-1/2, 0)`, the
linear coefficient is `1/Γ(1) = 1`, and every later coefficient lies in `[0, 1]`. Hence
`g (1/2) > 0 > g 0`, which gives a zero of the target function in `(-1/2, 0)`, while `g (-x) < 0`
for `0 ≤ x ≤ 1/2`, so there is no positive zero of modulus at most `1/2`.
-/

/-- The coefficients at `α = 3/2`. -/
noncomputable def mlCoeff (n : ℕ) : ℝ :=
  (Real.Gamma (3 / 2 * (n : ℝ) + (3 / 2 - 2)))⁻¹

/-- The real power series whose value at `-x` is the target function at `x`. -/
noncomputable def mlSeries (t : ℝ) : ℝ := ∑' n : ℕ, t ^ n * mlCoeff n

theorem ml_gamma_neg_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  have e : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e, Real.Gamma_one_half_eq] at h
  linarith

theorem ml_one_lt_sqrt_pi : 1 < Real.sqrt Real.pi := by
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith [Real.pi_gt_three]

theorem mlCoeff_zero : mlCoeff 0 = -(2 * Real.sqrt Real.pi)⁻¹ := by
  have e : (3 / 2 * ((0 : ℕ) : ℝ) + (3 / 2 - 2)) = -1 / 2 := by norm_num
  rw [mlCoeff, e, ml_gamma_neg_half, neg_mul, inv_neg]

theorem mlCoeff_zero_neg : mlCoeff 0 < 0 := by
  have h := ml_one_lt_sqrt_pi
  rw [mlCoeff_zero]
  have : 0 < (2 * Real.sqrt Real.pi)⁻¹ := by positivity
  linarith

theorem mlCoeff_zero_gt : -(1 / 2) < mlCoeff 0 := by
  have h := ml_one_lt_sqrt_pi
  rw [mlCoeff_zero]
  have : (2 * Real.sqrt Real.pi)⁻¹ < (2 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  norm_num at this ⊢
  linarith

theorem mlCoeff_one : mlCoeff 1 = 1 := by
  have e : (3 / 2 * ((1 : ℕ) : ℝ) + (3 / 2 - 2)) = 1 := by norm_num
  rw [mlCoeff, e, Real.Gamma_one, inv_one]

theorem ml_gamma_ge_one (n : ℕ) :
    1 ≤ Real.Gamma (3 / 2 * ((n + 2 : ℕ) : ℝ) + (3 / 2 - 2)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (2 : ℝ) ≤ 3 / 2 * ((n + 2 : ℕ) : ℝ) + (3 / 2 - 2) := by
    push_cast
    linarith
  have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2) h2
  rwa [Real.Gamma_two] at h

theorem mlCoeff_tail_nonneg (n : ℕ) : 0 ≤ mlCoeff (n + 2) :=
  inv_nonneg.2 (le_trans zero_le_one (ml_gamma_ge_one n))

theorem mlCoeff_tail_le (n : ℕ) : mlCoeff (n + 2) ≤ 1 :=
  inv_le_one_of_one_le₀ (ml_gamma_ge_one n)

theorem mlCoeff_abs_le (n : ℕ) : |mlCoeff n| ≤ 1 := by
  match n with
  | 0 =>
    rw [abs_le]
    constructor <;> linarith [mlCoeff_zero_neg, mlCoeff_zero_gt]
  | 1 => rw [mlCoeff_one, abs_one]
  | n + 2 =>
    rw [abs_of_nonneg (mlCoeff_tail_nonneg n)]
    exact mlCoeff_tail_le n

theorem ml_term_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖t ^ n * mlCoeff n‖ ≤ (1 / 2 : ℝ) ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |t| ^ n * |mlCoeff n| ≤ (1 / 2 : ℝ) ^ n * 1 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht n) (mlCoeff_abs_le n)
          (abs_nonneg _) (by positivity)
    _ = (1 / 2 : ℝ) ^ n := mul_one _

theorem ml_summable {t : ℝ} (ht : |t| ≤ 1 / 2) : Summable fun n : ℕ => t ^ n * mlCoeff n :=
  Summable.of_norm_bounded summable_geometric_two fun n => ml_term_bound n ht

theorem ml_split {t : ℝ} (ht : |t| ≤ 1 / 2) :
    mlSeries t = mlCoeff 0 + t + ∑' n : ℕ, t ^ (n + 2) * mlCoeff (n + 2) := by
  have h := (ml_summable ht).sum_add_tsum_nat_add 2
  rw [mlSeries, ← h, Finset.sum_range_succ, Finset.sum_range_one, mlCoeff_one]
  ring

theorem ml_half_pos : 0 < mlSeries (1 / 2) := by
  rw [ml_split (by rw [abs_of_pos (by norm_num)])]
  have h : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * mlCoeff (n + 2) :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (mlCoeff_tail_nonneg n)
  linarith [mlCoeff_zero_gt]

theorem ml_zero_neg : mlSeries 0 < 0 := by
  rw [ml_split (by norm_num)]
  have h : (∑' n : ℕ, (0 : ℝ) ^ (n + 2) * mlCoeff (n + 2)) = 0 := by
    simp
  rw [h]
  linarith [mlCoeff_zero_neg]

theorem ml_neg_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : mlSeries (-x) < 0 := by
  have hx : |-x| ≤ 1 / 2 := by rwa [abs_neg, abs_of_nonneg h0]
  rw [ml_split hx]
  have hgeo : Summable fun n : ℕ => x ^ 2 * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  have hs : Summable fun n : ℕ => (-x) ^ (n + 2) * mlCoeff (n + 2) :=
    (summable_nat_add_iff 2).2 (ml_summable hx)
  have hle : (∑' n : ℕ, (-x) ^ (n + 2) * mlCoeff (n + 2)) ≤
      ∑' n : ℕ, x ^ 2 * (1 / 2 : ℝ) ^ n := by
    refine hs.tsum_le_tsum (fun n => ?_) hgeo
    calc (-x) ^ (n + 2) * mlCoeff (n + 2) ≤ |(-x) ^ (n + 2) * mlCoeff (n + 2)| := le_abs_self _
      _ = x ^ (n + 2) * |mlCoeff (n + 2)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg h0]
      _ ≤ x ^ (n + 2) * 1 :=
          mul_le_mul_of_nonneg_left (mlCoeff_abs_le _) (pow_nonneg h0 _)
      _ = x ^ 2 * x ^ n := by ring
      _ ≤ x ^ 2 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (by positivity)
  rw [tsum_mul_left, tsum_geometric_two] at hle
  nlinarith [mlCoeff_zero_neg]

theorem ml_continuousOn : ContinuousOn mlSeries (Set.Icc 0 (1 / 2)) := by
  refine continuousOn_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => ?_)
    summable_geometric_two (fun n t ht => ?_)
  · exact ((continuous_pow n).mul continuous_const).continuousOn
  · exact ml_term_bound n (by rw [abs_of_nonneg ht.1]; exact ht.2)

theorem ml_exists_zero : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / 2 ∧ mlSeries r = 0 := by
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) ml_continuousOn
  obtain ⟨r, hr, hr0⟩ := h ⟨ml_zero_neg.le, ml_half_pos.le⟩
  exact ⟨r, hr.1, hr.2, hr0⟩

/-- At a real point the target function is the real series evaluated at the opposite point. -/
theorem ml_target_eq (x : ℝ) :
    (∑' n : ℕ, (-(x : ℂ)) ^ n /
      Complex.Gamma (Complex.ofReal (3 / 2 * (n : ℝ) + (3 / 2 - 2)))) =
      ((mlSeries (-x) : ℝ) : ℂ) := by
  rw [mlSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.Gamma_ofReal, mlCoeff, div_eq_mul_inv]
  push_cast
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨p, hp, hfp, -, hmin⟩ := h (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, hr0, hr1, hr⟩ := ml_exists_zero
  have hz := hmin ((-r : ℝ) : ℂ) (by
    have e := ml_target_eq (-r)
    rw [neg_neg, hr, Complex.ofReal_zero] at e
    exact e)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0] at hz
  have e := ml_target_eq p
  have hp0 : ((mlSeries (-p) : ℝ) : ℂ) = 0 := e.symm.trans hfp
  exact absurd (Complex.ofReal_eq_zero.1 hp0) (ml_neg_of_mem hp.le (hz.trans hr1)).ne
