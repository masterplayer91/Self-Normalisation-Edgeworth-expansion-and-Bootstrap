import HD44.XGSpatial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

theorem base_freq_lower (_kp : 0 < κ) (law : Laws P M κ K b ρ) (u : I → Bool) (v : I → ℝ) :
    κ * len I v ^ 2 ≤ quadratic P (signDir (selectSigns I u) (extendI I v)) := by
  have h := (law.spec (signDir (selectSigns I u) (extendI I v))).1
  rwa [Uniform.Cubic.sign_norm (select_abs I u),←(Real.sq_sqrt (by positivity :
    0 ≤ ∑ i,extendI I v i ^ 2))] at h

theorem base_freq_major (kp : 0 < κ) (law : Laws P M κ K b ρ) (u : I → Bool) (v : I → ℝ) :
    exp (-quadratic P (signDir (selectSigns I u) (extendI I v))/2) ≤
    exp (-(κ/4)*len I v^2) := by
  rw [exp_le_exp]
  linarith only [base_freq_lower kp law u v,mul_nonneg kp.le (sq_nonneg (len I v))]

theorem gaussianWave_cont (P : RowLaw p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (gaussianWave P I κ u)) := by
  have ex : Continuous (extendI I) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ I
    · simp only [extendI,hi,dif_pos]; exact continuous_apply _
    simp only [extendI,hi,dif_neg,not_false_eq_true]; exact continuous_const
  unfold Function.uncurry gaussianWave gaussEnvelope quadratic signDir
  fun_prop

theorem gaussian_slack (n : ℕ) [NeZero n] (kp : 0 < κ)
    (law : Laws P M κ K b ρ) (ne : I.Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ A : ℝ,
      ∀ (u : I → Bool) (f : (I → ℝ) → (I → ℝ) → ℂ),
      (∀ x v, ‖f x v‖ ≤ C * Real.exp (ε * (1+len I x+len I v)^2)) →
      Tiles.Inversion.Decay n A (fun x v => gaussianWave P I κ u x v * f x v) := by
  let ε := min ((1+|K|)⁻¹/8) (κ/16)
  have ep : 0 < ε := by unfold ε; positivity
  have e₁ : 4*ε ≤ (1+|K|)⁻¹/2 := by
    linarith only [show ε ≤ (1+|K|)⁻¹/8 from min_le_left _ _]
  have e₂ : 4*ε ≤ κ/4 := by linarith only [show ε ≤ κ/16 from min_le_right _ _]
  let d := √(I.card:ℝ)*√(Dsize n p)
  have pos : 0 < (I.card:ℝ)*Dsize n p :=
    mul_pos (by exact_mod_cast ne.card_pos) (zero_lt_one.trans_le size_lb)
  refine ⟨ε,ep,?_⟩
  intro C
  refine ⟨(C+3*ε+2*(d^2/(4*ε)))/((I.card:ℝ)*Dsize n p),?_⟩
  intro u f bd x v
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I (fun i _ => Uniform.Cubic.select_abs I u i) x
  let θ := canonicalTilt P I (selectSigns I u) κ x
  have hx : -(∑ j,θ j*extendI I x j)/2 ≤ -4*ε*len I x^2 := by
    have h : (1+|K|)⁻¹ * len I x ^ 2 ≤ ∑ j, θ j * extendI I x j :=
      spatial kp law (Uniform.Cubic.select_abs I u) ht th
    linarith only [h,mul_le_mul_of_nonneg_right e₁ (sq_nonneg (len I x))]
  have hv : -(κ/4)*len I v^2 ≤ -4*ε*len I v^2 := by
    linarith only [mul_le_mul_of_nonneg_right e₂ (sq_nonneg (len I v))]
  have cf : ‖f x v‖ ≤ exp (C + ε*(1+len I x+len I v)^2) := by
    rw [exp_add]
    exact (bd x v).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp C)) (exp_pos _).le)
  rw [norm_mul,gaussianWave,norm_mul,gaussEnvelope,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (base_freq_major kp law u v)
    (exp_pos _).le) cf (norm_nonneg _) (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp,div_mul_cancel₀ _ pos.ne']
  exact Tiles.Slack.dissipate (d:=d) ep hx hv C


end HD44.Six.Counts.SparseRank.Pop
