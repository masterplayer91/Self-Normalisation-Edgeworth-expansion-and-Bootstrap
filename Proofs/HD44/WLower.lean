import HD44.WLowerCore
import HD44.RInterFaceRadial
import HD44.RLevelFaceVolume
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On signDir sign_on sign_norm len)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {M κ K L H B : ℝ}


/-- Uniform Gaussian decay of the lower Taylor polynomial throughout the
inner ball. The proof includes the zero-frequency point. -/
theorem uniform_lower (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (hn : 0 ≤ H) :
    ∃ A g : ℝ, 0 ≤ A ∧ 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → (∀ j, |s j| = 1) →
    ∀ q t : ℝ, (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ B) →
    ∀ v ∈ innerBall n I H,
      ‖radialTaylor Y q t s θ ν I v‖ ≤
        exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card) := by
  obtain ⟨g,gp,τ,tt,fitted⟩ := MarkLF.uniform_mixed mn kp kn ln (by norm_num : (1:ℝ) ≤ 3) H
  obtain ⟨τ',pp,h'⟩ := MarkLF.low_cut H L
  let W := (1+MarkLF.factorPrice 3 M K L)^3
  have wn : 0 ≤ W := by unfold W MarkLF.factorPrice; positivity
  let A := MarkLF.kPrice M L + W*(B*(L+1+H))
  refine ⟨max 0 A,g,le_max_left ..,gp,min τ (min τ' (Mill.limit 1 M K)),
    lt_min tt (lt_min pp (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn' hp' rate P Y std law des ν hv I ne io θ s ht tp ss q t mass v vmem
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have ord := (h' n p r₂ I ne io).2.2.1
  have reg := reg_of_limit mn zero_lt_one std r₃ des
  obtain ⟨d,hd,unit,_,he⟩ := trial_radial ne Y q t s θ ν v
  have yp : 0 ≤ len I v := sqrt_nonneg _
  have yb : len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) := vmem
  have lo : |len I v| ≤ H*√(I.card:ℝ)*(√(Dsize n p))^3 := by
    rw [abs_of_nonneg yp]
    have h : 1 ≤ √(Dsize n p) := Real.one_le_sqrt.mpr size_lb
    exact yb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity))
  let z := MarkLF.faceCoef n (coefficients n (chart Y q t)) θ d (len I v)
  have mz : ∑ i,‖z i‖ ≤ B*(L+1+H)*I.card :=
    MarkLF.face_mass _ bn hn ln ht tp hd unit yp yb mass
  have h := MarkLF.lower_core fitted r₁ reg std law hv ne io ord (sign_on s ht)
    (by rw [sign_norm ss];exact tp) (sign_on s hd) ((sign_norm ss d).trans unit)
    lo faceDegree_le z faceLabels
  rw [he,trialTaylor]
  refine h.trans (exp_le_exp.mpr ?_)
  rw [add_assoc]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 A) (Nat.cast_nonneg I.card))
  rw [show A = MarkLF.kPrice M L + W*(B*(L+1+H)) from rfl,add_mul,mul_assoc W]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left mz wn)

end HD44.Six.Counts.SparseRank.TrialPoly
