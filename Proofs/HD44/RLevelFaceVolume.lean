import HD44.RLevelFaceTrial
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

def innerBall (n : ℕ) (I : Finset (Fin p)) (H : ℝ) :=
  {v : I → ℝ | len I v ≤ H*√(I.card:ℝ)*√(Dsize n p)}

theorem length_meas (I : Finset (Fin p)) : Measurable (len I) :=
  (Finset.measurable_sum _ (fun j _ => (Uniform.Cubic.extend_meas I j).pow_const 2)).sqrt

theorem ball_meas (n : ℕ) (I : Finset (Fin p)) (H : ℝ) :
    MeasurableSet (innerBall n I H) := measurableSet_le (length_meas I) measurable_const

theorem radial_volume (I : Finset (Fin p)) (gp : 0 < g) :
    Integrable (fun v : I → ℝ => exp (-g*len I v^2)) ∧
    (∫ v : I → ℝ,exp (-g*len I v^2)) = (√(Real.pi/g))^I.card := by
  have eq : (fun v : I → ℝ => exp (-g*len I v^2)) =
      fun v : I → ℝ => ∏ i, exp (-g*v i^2) := by
    funext v
    rw [Uniform.Cubic.len_sq,mul_sum,Real.exp_sum]
  rw [eq,integral_fintype_prod_eq_pow I (fun x : ℝ => exp (-g*x^2)),integral_gaussian,
    Fintype.card_coe]
  refine ⟨?_,rfl⟩
  apply Integrable.fintype_prod (f:=fun (_ : I) (x : ℝ) => exp (-g*x^2))
  intro i
  by_contra h
  have hz := integral_undef h
  rw [integral_gaussian] at hz
  have pp := pi_pos
  exact (show 0 < √(Real.pi/g) by positivity).ne' hz

def tiltPrice (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ) :=
  (∏ j : I,exp (-(θ j)*x j) / θ j) * exp (σ^2/2 * (∑ j,θ j^2))

theorem tiltPrice_nn (hp : ∀ j ∈ I,1 ≤ θ j) (x : Vec p) (σ : ℝ) :
    0 ≤ tiltPrice I θ x σ :=
  mul_nonneg (prod_nonneg fun j _ => div_nonneg (exp_pos _).le
    (zero_le_one.trans (hp j j.property))) (exp_pos _).le

/-- Keep each positive Laplace denominator. Dropping them would lose
one inverse threshold factor per selected face. -/
theorem tiltWeight_price (hp : ∀ j ∈ I,1 ≤ θ j) (x : Vec p) (σ : ℝ) (v : I → ℝ) :
    ‖posWeight I θ x v * prefactor I θ 0 σ v‖ ≤ tiltPrice I θ x σ := by
  rw [norm_mul,tiltPrice]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (prod_nonneg fun j _ =>
    div_nonneg (exp_pos _).le (zero_le_one.trans (hp j j.property)))
  · rw [posWeight,norm_prod]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro j _
    have h : 0 < θ j := zero_lt_one.trans_le (hp j j.property)
    have low : θ j ≤ ‖Uniform.Cubic.pair (θ j) (v j)‖ :=
      le_trans (by simpa [Uniform.Cubic.pair] using le_abs_self (θ j) :
        θ j ≤ |(Uniform.Cubic.pair (θ j) (v j)).re|) (Complex.abs_re_le_norm _)
    rw [norm_div,Complex.norm_exp]
    exact div_le_div₀ (exp_pos _).le (by simp [Uniform.Cubic.pair]) h low
  · rw [prefactor,Complex.norm_exp,exp_le_exp]
    simp only [Uniform.Cubic.pair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,
      Pi.zero_apply,Finset.sum_const_zero,neg_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

end HD44.Six.Counts.SparseRank.TrialPoly
