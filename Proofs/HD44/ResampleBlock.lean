import HD44.ScatterDesign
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

theorem splice_meas (S : Finset (Fin n)) :
    Measurable (fun x : Vec n × Vec n => splice S x.1 x.2) := by
  apply measurable_pi_lambda
  intro i
  unfold splice
  split <;> fun_prop

theorem splice_mp (Q : Fin n → ProbabilityMeasure ℝ) (S : Finset (Fin n)) :
    MeasurePreserving (fun x : Vec n × Vec n => splice S x.1 x.2)
      ((indRows Q).prod (indRows Q)) (indRows Q) := by
  refine ⟨splice_meas S, Eq.symm (Measure.pi_eq ?_)⟩
  intro f hf
  let l := fun i => if i ∈ S then Set.univ else f i
  let r := fun i => if i ∈ S then f i else Set.univ
  have eq : (fun x : Vec n × Vec n => splice S x.1 x.2) ⁻¹' Set.univ.pi f =
      Set.univ.pi l ×ˢ Set.univ.pi r := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> by_cases e : i ∈ S <;>
        simp_all only [l,r,splice,e,if_true,if_false,Set.mem_univ]
      · simpa [e] using h i
      · simpa [e] using h i
    · rintro ⟨a,b⟩ i
      by_cases e : i ∈ S
      · simpa [splice,r,e] using b i
      · simpa [splice,l,e] using a i
  rw [Measure.map_apply (splice_meas S) (MeasurableSet.univ_pi hf),eq,Measure.prod_prod,
    indRows, Measure.pi_pi,Measure.pi_pi,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [l,r,h]

/-- Bounded conditional replacement with a single payment for the excluded chart. -/
theorem pay_exception {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (f g : E → ℂ) (U : Set E)
    (um : MeasurableSet U) (fi : Integrable f μ) (gi : Integrable g μ)
    (gb : ∀ x, ‖g x‖ ≤ C) (eq : ∀ᵐ x ∂μ, x ∈ U → f x = g x)
    (zero : ∀ x, x ∉ U → f x = 0) :
    ‖∫ x,f x ∂μ‖ ≤ ‖∫ x,g x ∂μ‖ + μ.real Uᶜ * C := by
  have h : ‖∫ x,f x - g x ∂μ‖ ≤ ∫ x, Uᶜ.indicator (fun _ => C) x ∂μ := by
    apply norm_integral_le_of_norm_le ((integrable_const C).indicator um.compl)
    filter_upwards [eq] with x hx
    by_cases e : x ∈ U
    · simp [hx e,e]
    · simpa [e,zero x e] using gb x
  rw [integral_sub fi gi,integral_indicator_const C um.compl,smul_eq_mul] at h
  linarith only [(norm_sub_norm_le _ _).trans h]

end Cubic
end Uniform
end HD44.Six
