import HD44.BlurTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

theorem len_sq (I : Finset (Fin p)) (v : I → ℝ) :
    len I v^2 = ∑ i,v i^2 := by
  rw [len,Real.sq_sqrt (by positivity)]
  have a : ∑ j ∈ I,extendI I v j^2 = ∑ j,extendI I v j^2 := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp [extendI,hj]
  rw [←a,Finset.sum_subtype I (fun j => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  simp [extendI,i.property]

def gau (σ : ℝ) (I : Finset (Fin p)) (v : I → ℝ) :=
  exp (-(σ^2/4)*len I v^2)

theorem gau_volume (I : Finset (Fin p)) (sp : 0 < σ) (low : 1 ≤ σ*(n:ℝ)^2) :
    Integrable (gau σ I) ∧
    (∫ v,gau σ I v) ≤ exp ((2*√Real.pi+2)*((I.card:ℝ)*Dsize n p)) := by
  have eq : gau σ I = fun v : I → ℝ => ∏ i,exp (-(σ^2/4)*v i^2) := by
    funext v
    rw [gau,len_sq,mul_sum,Real.exp_sum]
  rw [eq,integral_fintype_prod_eq_pow I (fun x : ℝ => exp (-(σ^2/4)*x^2)),
    integral_gaussian,Fintype.card_coe]
  have pp := Real.pi_pos
  constructor
  · apply Integrable.fintype_prod (f:=fun (_ : I) (x : ℝ) => exp (-(σ^2/4)*x^2))
    intro i
    by_contra h
    have hz := integral_undef h
    rw [integral_gaussian] at hz
    exact (show 0 < √(Real.pi/(σ^2/4)) by positivity).ne' hz
  · have s : √(Real.pi/(σ^2/4)) ≤ 2*√Real.pi*(n:ℝ)^2 := by
      rw [show Real.pi/(σ^2/4) = (2*√Real.pi/σ)^2 by
        rw [div_pow,mul_pow,Real.sq_sqrt pp.le];ring,
        Real.sqrt_sq (by positivity),div_le_iff₀ sp]
      linarith only [mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg Real.pi)]
    rw [show (2*√Real.pi+2)*((I.card:ℝ)*Dsize n p) =
      I.card*((2*√Real.pi+2)*Dsize n p) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (s.trans (cube_side (by positivity))) _

theorem gau_integral {E : Set (I → ℝ)} {f : (I → ℝ) → ℂ}
    (sp : 0 < σ) (low : 1 ≤ σ*(n:ℝ)^2) (me : MeasurableSet E) (mf : Measurable f)
    (price : ∀ v ∈ E, ‖f v‖ ≤ exp (-(G+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p)) * gau σ I v) :
    IntegrableOn f E ∧ ‖∫ v in E, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let d := exp (-(G+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p))
  obtain ⟨ig,base⟩ := gau_volume I sp low
  have maj := ig.const_mul d
  have h : ∀ᵐ v ∂volume.restrict E, ‖f v‖ ≤ d * gau σ I v :=
    (ae_restrict_iff' me).mpr (Eventually.of_forall price)
  refine ⟨Integrable.mono' maj.integrableOn mf.aestronglyMeasurable h,
    (norm_integral_le_of_norm_le maj.integrableOn h).trans ?_⟩
  have pos : 0 ≤ d := (exp_pos _).le
  refine (setIntegral_le_integral maj (Eventually.of_forall fun v => mul_nonneg pos
    (show 0 ≤ gau σ I v from (exp_pos _).le))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left base pos).trans_eq ?_
  unfold d
  rw [←exp_add];congr 1;ring

end Cubic
end Uniform
end HD44.Six
