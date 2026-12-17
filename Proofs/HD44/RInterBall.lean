import HD44.RLevelFaceMajor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

open Uniform.Cubic (faceWave On signDir contract faceScore extendI len blockTransform Tilts selectSigns select_abs)
open Wild45 (W₁ W₂)
variable {L G g τ : ℝ} {θ s₁ : Vec p} {ν : ProbabilityMeasure ℝ}

variable {F : Mat p} {x₁ : Vec p} {σ R U : ℝ}

def ballFactor (M A U g : ℝ) :=
  U * exp A * (1+(4+2*M)^2) * exp 4 * √(Real.pi / min g 1)

theorem ball_factor_nn (M A : ℝ) (un : 0 ≤ U) (g : ℝ) : 0 ≤ ballFactor M A U g := by
  unfold ballFactor
  positivity

theorem tiltPrice_upper (hp : ∀ j ∈ I,1 ≤ θ j)
    (hx : ∀ j ∈ I, 0 ≤ x₁ j) (sp : 0 ≤ σ) (su : σ ≤ 1)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) :
    tiltPrice I θ x₁ σ ≤ exp (L*((I.card:ℝ)*Dsize n p)) := by
  have a : (∏ j : I, exp (-(θ j)*x₁ j) / θ j) ≤ 1 := by
    apply prod_le_one
    · exact fun j _ => div_nonneg (exp_pos _).le (zero_le_one.trans (hp j j.property))
    intro j _
    have hj := hp j j.property
    rw [div_le_iff₀ (zero_lt_one.trans_le hj), one_mul]
    exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (zero_le_one.trans hj)) (hx j j.property))).trans hj
  refine (mul_le_of_le_one_left (exp_pos _).le a).trans (exp_le_exp.mpr ?_)
  exact (mul_le_of_le_one_left (by positivity) (show σ^2/2 ≤ 1 by nlinarith)).trans tp

theorem ball_factor_bound (ne : I.Nonempty) (un : 0 ≤ U) (M A g : ℝ) :
    U^I.card * exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 *
      (√(Real.pi / min g 1))^I.card ≤ ballFactor M A U g ^ I.card := by
  have e : exp (A*I.card) = exp A ^ I.card := by rw [mul_comm, exp_nat_mul]
  have h : (I.card:ℝ)^4 ≤ exp 4 ^ I.card := by
    have hp : (I.card:ℝ) ≤ exp (I.card:ℝ) := by linarith [Real.add_one_le_exp (I.card:ℝ)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 4).trans_eq ?_
    rw [←exp_nat_mul,←exp_nat_mul]
    push_cast
    ring_nf
  have b : 1+(4+2*M)^2 ≤ (1+(4+2*M)^2)^I.card :=
    le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) ne.card_pos.ne'
  rw [e]
  simp only [ballFactor,mul_pow]
  gcongr

theorem ball_small (rate : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (hp : ∀ j ∈ I,1 ≤ θ j)
    (hx : ∀ j ∈ I, 0 ≤ x₁ j) (sp : 0 ≤ σ) (su : σ ≤ 1)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (pay : H^2 + L + 1 + R ≤ G) :
    tiltPrice I θ x₁ σ * exp ((H^2-G)*((I.card:ℝ)*Dsize n p)) *
      (√(Real.pi / min g 1))^I.card ≤ exp (-R*((I.card:ℝ)*Dsize n p)) := by
  have low := Osc.size_of_rate rate
  have vol : √(Real.pi / min g 1) ≤ exp (Dsize n p) := by
    linarith only [low,Real.add_one_le_exp (Dsize n p)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (tiltPrice_upper hp hx sp su tp) (exp_pos _).le)
    (pow_le_pow_left₀ (sqrt_nonneg _) vol I.card) (by positivity) (by positivity)).trans ?_
  rw [←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
  have kd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) (zero_le_one.trans (size_lb (n:=n) (p:=p)))
  linarith only [mul_le_mul_of_nonneg_right pay kd]

end HD44.Six.Counts.SparseRank.TrialPoly
