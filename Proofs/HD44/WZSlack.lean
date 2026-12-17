import HD44.WZSlackBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

open Winner (freq)
open Osc.Cubic.Observed (piece blockEvent piece_meas threshold)
variable {h : ℝ}

namespace Slack
theorem dissipate {ε X V x v d : ℝ} (ep : 0 < ε)
    (hx : X ≤ -4*ε*x^2) (hv : V ≤ -4*ε*v^2) (C : ℝ) :
    X + V + (C + ε*(1+x+v)^2) ≤ C + 3*ε + 2*(d^2/(4*ε)) - d*x - d*v := by
  have sq : ε*(1+x+v)^2 ≤ ε * (3*(1+x^2+v^2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-x),sq_nonneg (1-v),sq_nonneg (x-v)]) ep.le
  have q (u : ℝ) : d*u - ε*u^2 ≤ d^2/(4*ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (d-2*ε*u)]
  linarith only [hx,hv,sq,q x,q v]
end Slack

/-- A fixed positive quadratic slack is available simultaneously for
every sign and all prefactors. It can depend on the fixed design. -/
theorem gaussian_slack (mn : 0 ≤ M) (kp : 0 < κ)
    (law : Laws P M κ K b ρ) (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y))
    (io : I.card ≤ order n p) (ne : I.Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ A : ℝ,
      ∀ (u : I → Bool) (f : (I → ℝ) → (I → ℝ) → ℂ),
      (∀ x v, ‖f x v‖ ≤ C * Real.exp (ε * (1+len I x+len I v)^2)) →
      Inversion.Decay n A (fun x v => gaussianWave Y I κ u x v * f x v) := by
  let ε := min ((Slack.gramBound Y)⁻¹/8) (κ/16)
  have gp := Slack.gramBound_pos Y
  have ep : 0 < ε := by unfold ε; positivity
  have e₁ : 4*ε ≤ (Slack.gramBound Y)⁻¹/2 := by
    linarith only [show ε ≤ (Slack.gramBound Y)⁻¹/8 from min_le_left _ _]
  have e₂ : 4*ε ≤ κ/4 := by linarith only [show ε ≤ κ/16 from min_le_right _ _]
  let d := √(I.card:ℝ)*√(Dsize n p)
  have pos : 0 < (I.card:ℝ)*Dsize n p :=
    mul_pos (by exact_mod_cast ne.card_pos) (zero_lt_one.trans_le size_lb)
  refine ⟨ε,ep,?_⟩
  intro C
  refine ⟨(C+3*ε+2*(d^2/(4*ε)))/((I.card:ℝ)*Dsize n p),?_⟩
  intro u f bd x v
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => Uniform.Cubic.select_abs I u i) x
  let θ := canonicalTilt Y I (selectSigns I u) κ x
  have hx : -(∑ j,θ j*extendI I x j)/2 ≤ -4*ε*len I x^2 := by
    have h : (Slack.gramBound Y)⁻¹ * len I x ^ 2 ≤ ∑ j, θ j * extendI I x j :=
      Slack.spatial (Uniform.Cubic.select_abs I u) ht th
    linarith only [h,mul_le_mul_of_nonneg_right e₁ (sq_nonneg (len I x))]
  have hv : -(κ/4)*len I v^2 ≤ -4*ε*len I v^2 := by
    linarith only [mul_le_mul_of_nonneg_right e₂ (sq_nonneg (len I v))]
  have cf : ‖f x v‖ ≤ exp (C + ε*(1+len I x+len I v)^2) := by
    rw [exp_add]
    exact (bd x v).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp C)) (exp_pos _).le)
  rw [norm_mul,gaussianWave,norm_mul,gaussEnvelope,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (base_freq_major mn kp law r cl io u v)
    (exp_pos _).le) cf (norm_nonneg _) (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp,div_mul_cancel₀ _ pos.ne']
  exact Slack.dissipate (d:=d) ep hx hv C

end HD44.Six.Counts.SparseRank.Tiles
