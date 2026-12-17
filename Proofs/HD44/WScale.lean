import HD44.FittedInversion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Uniform.Cubic
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {q T J : ℝ}


theorem shift_width_cut :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ k, k ≤ order n p → 2*(k:ℝ)^100*goalRate n p ≤ 1 := by
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).const_mul ((2:ℝ)^100)
  rw [mul_zero] at t
  obtain ⟨W,hw⟩ := eventually_atTop.1
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨exp (-max W 2)^4,by positivity,?_⟩
  intro n p hn hp rate k io
  obtain ⟨uw,u⟩ := max_le_iff.mp (cutoff_log rate).le
  obtain ⟨_,ku,_,eu⟩ := small_order u io
  have e : eps n p^4 ≤ eps n p := pow_le_of_le_one eps_pos.le eu (by decide)
  have a : 2^100*(logInv n p)^100*eps n p < 1/2 := by
    have h := hw _ uw
    rw [←mul_assoc,show exp (-logInv n p) = eps n p by
      rw [logInv,neg_neg,exp_log eps_pos]] at h
    exact h
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) ku 100) e
    (by positivity) (by positivity)
  rw [mul_pow] at h
  rw [←rate_eq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.trans a.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by norm_num)

theorem shift_width_eq (loc : Location n p q T) (r : ℝ)
    (side : r = 2*blurWidth n p k q ∨ r = -(2*blurWidth n p k q)) :
    |r| * q = 2*(k:ℝ)^100*goalRate n p := by
  have qp := loc.sp
  have gp := goal_pos (n:=n) (p:=p)
  have nn : 0 ≤ 2*blurWidth n p k q := by unfold blurWidth; positivity
  have e : |r| = 2*blurWidth n p k q := by
    rcases side with rfl|rfl
    · rw [abs_of_nonneg nn]
    · rw [abs_neg,abs_of_nonneg nn]
  rw [e,blurWidth,mul_assoc,div_mul_cancel₀ _ qp.ne',mul_assoc]

theorem smoothing_estimates (loc : Location n p q T) (ku : 1 ≤ (k:ℝ)) (jp : 1 ≤ J)
    (cut : J*T ≤ Dsize n p) (sm : blurWidth n p k q ≤ 1) :
    let σ := scaleB n p k J q
    0 < σ ∧ σ ≤ 1 ∧ 1 ≤ σ * (n:ℝ)^2 ∧ σ^2 * ((k:ℝ)*Dsize n p) ≤ 1 := by
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  have hj := one_le_mul_of_one_le_of_one_le jp kd
  have h : 1 ≤ heightB n p k J := Real.one_le_sqrt.mpr hj
  have hp : 0 < heightB n p k J := zero_lt_one.trans_le h
  have kp := zero_lt_one.trans_le ku
  have qp := loc.sp
  have gp := goal_pos (n:=n) (p:=p)
  have bp : 0 < blurWidth n p k q := by unfold blurWidth; positivity
  have hs : (k:ℝ)*Dsize n p ≤ heightB n p k J ^2 := by
    rw [heightB,Real.sq_sqrt (zero_le_one.trans hj)]
    exact le_mul_of_one_le_left (zero_le_one.trans kd) jp
  refine ⟨div_pos bp hp,div_le_one_of_le₀ (sm.trans h) hp.le,blur_lower loc ku jp cut,?_⟩
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [←mul_pow,scaleB,div_mul_cancel₀ _ hp.ne']
  exact pow_le_one₀ bp.le sm

/-- For each fixed smoothing constant, choose the small-rate cutoff before
both dimensions. The bounds apply to both sandwich shifts. -/
theorem trial_scale (T : ℝ) {J : ℝ} (jp : 1 ≤ J) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ q, Location n p q T → ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let σ := scaleB n p I.card J q
    let w := blurWidth n p I.card q
    0 < σ ∧ σ ≤ 1 ∧ 1 ≤ σ * (n:ℝ)^2 ∧ σ^2 * ((I.card:ℝ)*Dsize n p) ≤ 1 ∧
      ∀ r : ℝ, r = 2*w ∨ r = -(2*w) → |r| * q ≤ 1 := by
  obtain ⟨τ₁,p₁,h₁⟩ := width_cutoff T
  obtain ⟨τ₂,p₂,h₂⟩ := shift_width_cut
  refine ⟨min τ₁ (min τ₂ (exp (-(J*T))^4)),lt_min p₁ (lt_min p₂ (by positivity)),?_⟩
  intro n p hn hp rate q loc I ne io
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have ud : logInv n p ≤ Dsize n p := by linarith only
    [(Uniform.Cubic.log_dim_room (n:=n) (p:=p)).2, size_lb (n:=n) (p:=p)]
  obtain ⟨sp,su,sn,ss⟩ := smoothing_estimates loc ku jp ((cutoff_log r₃).le.trans ud)
    (h₁ n p r₁ q loc I.card io)
  exact ⟨sp,su,sn,ss,fun r side => (shift_width_eq loc r side).le.trans (h₂ n p r₂ I.card io)⟩

end HD44.Six.Counts.SparseRank.Tiles
