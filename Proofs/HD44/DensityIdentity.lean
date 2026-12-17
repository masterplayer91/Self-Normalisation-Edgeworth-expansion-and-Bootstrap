import HD44.TiltedFubini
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

def smoothDensity (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s x : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) :=
  ∫ w in chart Y l 51, ∏ j : I,normalDensity σ (faceScore Y l a s w j - x j) ∂sample ν n

theorem gau_int (I : Finset (Fin p)) (sp : 0 < σ) : Integrable (gau σ I) := by
  have eq : gau σ I = fun v : I → ℝ => ∏ i,exp (-(σ^2/4)*v i^2) := by
    funext v
    rw [gau,len_sq,mul_sum,Real.exp_sum]
  rw [eq]
  apply Integrable.fintype_prod (f:=fun (_ : I) (x : ℝ) => exp (-(σ^2/4)*x^2))
  intro i
  by_contra h
  have hz := integral_undef h
  rw [integral_gaussian] at hz
  exact (show 0 < √(Real.pi/(σ^2/4)) by positivity).ne' hz

theorem density_identity (hv : ν = W₁ ∨ ν = W₂)
    (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s x : Vec p) (ht : On θ I) (sp : 0 < σ) :
    Integrable (inversion Y l a s θ x ν I σ) ∧
    (∫ v,inversion Y l a s θ x ν I σ v) =
      (((2*Real.pi)^I.card * smoothDensity Y l a s x ν I σ : ℝ) : ℂ) := by
  have i := swap_int hv Y l a s θ x I σ (gau_int I sp)
  have eq : inversion Y l a s θ x ν I σ =
      fun v => ∫ w in chart Y l 51, twoWaves Y l a s θ x I σ v w ∂sample ν n := by
    funext v
    unfold twoWaves
    rw [integral_const_mul]
    rfl
  rw [eq]
  refine ⟨i.integral_prod_left,?_⟩
  rw [integral_integral_swap i]
  unfold twoWaves smoothDensity
  simp_rw [product_inverse ht x _ sp,integral_complex_ofReal,integral_const_mul]

theorem density_remainder (hv : ν = W₁ ∨ ν = W₂)
    (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s x : Vec p) (ht : On θ I) (sp : 0 < σ)
    (out : ‖∫ v in outside n I c₀,inversion Y l a s θ x ν I σ v‖ ≤ R) :
    IntegrableOn (inversion Y l a s θ x ν I σ) (outside n I c₀)ᶜ ∧
    ‖(((2*Real.pi)^I.card * smoothDensity Y l a s x ν I σ : ℝ) : ℂ) -
      ∫ v in (outside n I c₀)ᶜ,inversion Y l a s θ x ν I σ v‖ ≤ R := by
  obtain ⟨i,e⟩ := density_identity hv Y l a s x ht sp
  refine ⟨i.integrableOn,?_⟩
  rw [←e,←integral_add_compl (outside_meas n I c₀) i,add_sub_cancel_right]
  exact out

end Cubic
end Uniform
end HD44.Six
