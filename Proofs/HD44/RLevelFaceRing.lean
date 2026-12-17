import HD44.RLevelFaceInner
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}

open Uniform.Cubic (Tilts scaleB)
variable {R τ : ℝ}

/-- Only pointwise radial decay on the intermediate annulus is needed.
The smoothing factor pays for the volume of the region. -/
theorem ring_integral (hp : ∀ j ∈ I,1 ≤ θ j) (xn : ∀ j ∈ I,0 ≤ x j)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sp : 0 < σ) (su : σ ≤ 1) (low : 1 ≤ σ*(n:ℝ)^2) (hn : 0 ≤ H)
    (decay : ∀ d : Vec p, On d I → ∑ j,d j^2 = 1 → ∀ y : ℝ,
      H*√(I.card:ℝ)*√(Dsize n p) < y → y < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
      ‖faceWave Y (labels p) (coefficients n (chart Y q t)) s θ d y ν‖ ≤
        exp (-(G+L+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p))) :
    ringError Y q t s θ x ν I σ c₀ H ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have me := ((Uniform.Cubic.outside_meas n I c₀).compl).diff (ball_meas n I H)
  let f := signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ
  have mf : Measurable f :=
    (posWeight_meas ..).mul ((pre_meas ..).mul (Uniform.Cubic.transform_meas ..))
  apply (Uniform.Cubic.gau_integral (G:=G) sp low me mf ?_).2
  intro v hv
  have upper : len I v < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 := lt_of_not_ge hv.1
  have lower : H*√(I.card:ℝ)*√(Dsize n p) < len I v := lt_of_not_ge hv.2
  have vp : 0 < len I v := lt_of_le_of_lt (by positivity) lower
  obtain ⟨d,hd,unit,eq⟩ := Uniform.Cubic.radial Y (labels p) (coefficients n (chart Y q t))
    s θ ν I v vp
  have pre := Uniform.Cubic.pre_norm (x:=0) sp su (by simp) tp v
  unfold f signedTransform Uniform.Cubic.inversion
  rw [norm_mul,eq]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Uniform.Cubic.posWeight_norm hp xn v)).trans ?_
  rw [norm_mul]
  refine (mul_le_mul pre (decay d hd unit _ lower upper) (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [Uniform.Cubic.gau,←exp_add,←exp_add,exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg σ) (sq_nonneg (len I v))]

end HD44.Six.Counts.SparseRank.TrialPoly
