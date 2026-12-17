import HD44.LaplaceOrthant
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

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

variable {d₀ : ℝ} {b t : Vec p}

theorem pre_factor (I : Finset (Fin p)) (θ : Vec p) (v x : I → ℝ) (σ : ℝ) :
    prefactor I θ (extendI I x) σ v =
    posWave I θ v x * prefactor I θ 0 σ v := by
  have e (z : Vec p) : ∑ j,z j*extendI I x j = ∑ j : I,z j*x j := by
    rw [sum_on (d:=fun j => z j*extendI I x j) (I:=I) (by
      intro j h; simp [extendI,h])]
    apply sum_congr rfl
    intro i _
    simp [extendI,i.property]
  have eq : ∑ j : I,extendI I v j*x j = ∑ j : I, v j*x j := by
    apply sum_congr rfl
    intro i _
    simp [extendI,i.property]
  have u : ∑ j : I,-pair (θ j) (v j)*(x j:ℂ) =
      pair (-(∑ j : I,θ j*x j)) (-(∑ j : I,v j*x j)) := by
    rw [←sum_neg_distrib,←sum_neg_distrib,pair_sum]
    apply sum_congr rfl
    intro j _
    unfold pair;push_cast;ring
  unfold prefactor posWave
  rw [e,e,eq,←Complex.exp_sum,u,←Complex.exp_add]
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,neg_zero,zero_add]
  unfold pair;push_cast
  ring_nf

theorem wave_fubini (hp : ∀ j ∈ I,1 ≤ θ j) (t : Vec p) {f : (I → ℝ) → ℂ}
    (hi : Integrable f) (mf : Measurable f) :
    Integrable (fun v => posWeight I θ t v * f v) ∧
    (∫ x in orthant I t,∫ v,posWave I θ v x*f v) =
       ∫ v,posWeight I θ t v*f v := by
  have joint : Integrable (Function.uncurry (fun x v => posWave I θ v x * f v))
      ((volume.restrict (orthant I t)).prod volume) := by
    refine Integrable.mono' ((atten_int hp t).mul_prod hi.norm) ?_ ?_
    · exact (Measurable.stronglyMeasurable (by
        unfold Function.uncurry posWave pair
        fun_prop)).aestronglyMeasurable
    filter_upwards with z
    simp only [Function.uncurry,norm_mul,abs_posWave,le_refl]
  have h (v : I → ℝ) :
      (∫ x in orthant I t,posWave I θ v x * f v) = posWeight I θ t v * f v := by
    rw [integral_mul_const,wave_value hp]
  constructor
  · have y := joint.integral_prod_right
    simp only [Function.uncurry,h] at y
    exact y
  · rw [integral_integral_swap joint]
    simp_rw [h]

def signedTransform (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ t : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :=
  posWeight I θ t v * inversion Y l a s θ 0 ν I σ v

theorem signed_exchange (hv : ν = W₁ ∨ ν = W₂) (ht : On θ I)
    (hp : ∀ j ∈ I, 1 ≤ θ j) (sp : 0 < σ)
    (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (s t : Vec p) :
    Integrable (signedTransform Y l a s θ t ν I σ) ∧
    (∫ v,signedTransform Y l a s θ t ν I σ v) =
      (((2*Real.pi)^I.card * (∫ x in orthant I t,
        smoothDensity Y l a s (extendI I x) ν I σ) : ℝ) : ℂ) := by
  have md := (pre_meas I θ 0 σ).mul (transform_meas Y l a s θ ν I)
  obtain ⟨hi,e⟩ := wave_fubini hp t (density_identity hv Y l a s 0 ht sp).1 md
  refine ⟨hi,?_⟩
  unfold signedTransform
  rw [←e,←integral_const_mul,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  refine Eq.trans ?_ (density_identity hv Y l a s (extendI I x) ht sp).2
  apply integral_congr_ae
  filter_upwards with v
  unfold inversion
  rw [pre_factor,mul_assoc]

end Cubic
end Uniform
end HD44.Six
