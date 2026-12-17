import HD44.SignedGaussian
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

def cutProd (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (σ : ℝ) (w : Vec n) (x : I → ℝ) :=
  ∏ j : I,cutDensity σ (faceScore Y l a s w j) (t j) (x j)

theorem cut_nonneg (sp : 0 < σ) (a t x : ℝ) : 0 ≤ cutDensity σ a t x := by
  apply Set.indicator_nonneg
  intro y _
  have d := GaussianPair.dens0_pos
  unfold normalDensity
  positivity

theorem cut_prod_integral (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (σ : ℝ) (w : Vec n) :
    (∫ x,cutProd Y l a s t I σ w x) =
      ∏ j : I,∫ x,cutDensity σ (faceScore Y l a s w j) (t j) x :=
  integral_fintype_prod_eq_prod (E:=fun _ => ℝ) I
    (fun j => cutDensity σ (faceScore Y l a s w j) (t j))

theorem cut_prod_bound (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) (w : Vec n) :
    (∫ x,‖cutProd Y l a s t I σ w x‖) ≤ 1 := by
  have h (x) : ‖cutProd Y l a s t I σ w x‖ = cutProd Y l a s t I σ w x :=
    Real.norm_of_nonneg (prod_nonneg fun _ _ => cut_nonneg sp _ _ _)
  simp_rw [h,cut_prod_integral]
  refine prod_le_one (fun j _ => integral_nonneg fun x => cut_nonneg sp _ _ _) ?_
  intro j _
  rw [cut_probability sp 1 (abs_of_pos zero_lt_one)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one

theorem cut_joint (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s t : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) (ν : ProbabilityMeasure ℝ) :
    Integrable (Function.uncurry (cutProd Y l a s t I σ))
      (((sample ν n).restrict (chart Y l 51)).prod volume) := by
  have m := score_meas Y l a s
  have mf : Measurable (Function.uncurry (cutProd Y l a s t I σ)) := by
    apply Finset.measurable_prod
    intro j _
    let E : Set (Vec n × (I → ℝ)) := {z | t j < z.2 j}
    have me : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
    have g : Measurable (fun z : Vec n × (I → ℝ) =>
      normalDensity σ (faceScore Y l a s z.1 j-z.2 j)) := by
        have u : Measurable (fun z : Vec n × (I → ℝ) => faceScore Y l a s z.1 j-z.2 j) :=
          ((m j).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)
        exact measurable_const.mul ((((u.pow_const 2).neg).div_const _).exp)
    exact g.indicator me
  rw [integrable_prod_iff mf.aestronglyMeasurable]
  constructor
  · filter_upwards with w
    exact Integrable.fintype_prod (f:=fun j : I =>
      cutDensity σ (faceScore Y l a s w j) (t j)) (fun j => cut_int sp _ _)
  · refine Integrable.mono' (integrable_const (1:ℝ))
      (mf.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact cut_prod_bound Y l a s t I sp w

end Cubic
end Uniform
end HD44.Six
