import ShortGaussEnvelope
/-! Finite real basis estimates for operator-valued derivatives. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {p : ℕ} {V : Set X}
variable [FiniteDimensional ℝ X]
variable {f g : Kernel ι X p}

abbrev index (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := Fin (Module.finrank ℝ X)
def base (j : index X) : X := Module.finBasis ℝ X j
def coord (j : index X) : X →L[ℝ] ℝ := ((Module.finBasis ℝ X).coord j).toContinuousLinearMap

theorem splitL (D : X →L[ℝ] ℝ) :
    D = ∑ j : index X, D (base j) • coord j := by
  ext x
  rw [ContinuousLinearMap.sum_apply]
  change D x = ∑ j, D (base j) * ((Module.finBasis ℝ X).repr x) j
  conv_lhs => rw [← (Module.finBasis ℝ X).sum_repr x]
  rw [map_sum]; apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem boundL {C : index X → ℝ} (D : X →L[ℝ] ℝ)
    (h : ∀ j, ‖D (base j)‖ ≤ C j) : ‖D‖ ≤ ∑ j, C j * ‖coord j‖ := by
  conv_lhs => rw [splitL D]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro j _
  exact (norm_smul_le (D (base j)) (coord j)).trans (mul_le_mul_of_nonneg_right (h j) (norm_nonneg (coord j)))

theorem integral_derivative_bound (Q : ι → X → Vec p → X →L[ℝ] ℝ)
    (hq : ∀ v, Controlled V (fun i t y => Q i t y v)) (hg : Controlled V g) (dg : Decays V g) :
    ∃ b : Vec p → ℝ, Integrable b ∧ ∀ i, ∀ t ∈ V,
      Integrable (fun y => exp (g i t y) • Q i t y) ∧
      ∀ y, ‖exp (g i t y) • Q i t y‖ ≤ b y := by
  choose M mi mn mb using fun j : index X => integrable_envelope (hq (base j)) dg
  refine ⟨fun y => ∑ j, M j y * ‖coord j‖,
    integrable_finset_sum _ (fun j _ => (mi j).mul_const _),?_⟩
  intro i t ht
  constructor
  · have eq : (fun y => exp (g i t y) • Q i t y) =
        fun y => ∑ j, (Q i t y (base j) * exp (g i t y)) • coord j := by
      funext y
      conv_lhs => rw [splitL (Q i t y)]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul,mul_comm]
    rw [eq]
    apply integrable_finset_sum; intro j _
    apply Integrable.smul_const
    apply (mi j).mono' (((hq (base j)).measurable i t).mul (hg.measurable i t).exp).aestronglyMeasurable
    exact ae_of_all _ (mb j i t ht)
  · intro y
    apply boundL (C:=fun j => M j y)
    intro j
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]
    exact mb j i t ht y

end SelfNormalized.FixedEndpoint.Short
