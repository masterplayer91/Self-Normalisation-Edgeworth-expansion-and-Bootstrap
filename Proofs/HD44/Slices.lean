import SelfNormalized.Section832Transfer
import Wild45.Refresh
import HD44.Budget
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

open Wild45 (setAt setAt_mp)
open OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem sliced {F : Ω × E → Ω} (mp : MeasurePreserving F (μ.prod ν) μ)
    {V : Ω → ℝ} {f : E → ℝ} (vm : Measurable V) (fi : Integrable f ν)
    (id : ∀ x y, V (F (x,y)) = f y) : Integrable V μ := by
  apply (mp.integrable_comp vm.aestronglyMeasurable).mp
  have e : V ∘ F = fun z => f z.2 := funext fun z => id _ _
  rw [e]
  simpa using (integrable_const (μ:=μ) (1:ℝ)).mul_prod fi

theorem on_slice {F : Ω × E → Ω} (mp : MeasurePreserving F (μ.prod ν) μ)
    {V : Ω → ℝ} {f : E → ℝ} (vm : Measurable V) (fi : Integrable f ν)
    (id : ∀ x y, V (F (x,y)) = f y)
    {S : Set Ω} (sm : MeasurableSet S) {b : E → ℝ} (bi : Integrable b ν)
    (bd : ∀ y, μ.real {x|F (x,y) ∈ S} * f y ≤ b y) :
    (∫ x, S.indicator V x ∂μ) ≤ ∫ y,b y ∂ν := by
  have im := (vm.indicator sm).aestronglyMeasurable (μ:=μ)
  have it := ((mp.integrable_comp im).mpr ((sliced mp vm fi id).indicator sm))
  have q := integral_map (μ:=μ.prod ν) (f:=S.indicator V) mp.measurable.aemeasurable (vm.indicator sm).aestronglyMeasurable
  rw [mp.map_eq] at q
  rw [q]
  have q2 := integral_prod_symm _ it
  simp only [Function.comp_def] at q2
  rw [q2]
  refine integral_mono it.integral_prod_right bi ?_
  intro y
  have e : (fun x => S.indicator V (F (x,y))) =
      {x|F (x,y) ∈ S}.indicator (fun _ => f y) := by
    funext x
    simp [Set.indicator,id]
  change (∫ x, S.indicator V (F (x,y)) ∂μ) ≤ b y
  have mS : MeasurableSet {x|F (x,y) ∈ S} := (mp.measurable.comp
    (measurable_id.prodMk (measurable_const (a:=y))) sm)
  rw [e,integral_indicator mS,setIntegral_const,smul_eq_mul]
  exact bd y
end

variable {E : Type*} [MeasurableSpace E]
def update2 (i j : Fin n) (z : (Fin n → E) × E × E) :=
  setAt j (setAt i z.1 z.2.1) z.2.2

theorem update2_preserves (P : ProbabilityMeasure E) (i j : Fin n) :
    MeasurePreserving (update2 i j)
      ((sample P n).prod ((P:Measure E).prod (P:Measure E))) (sample P n) := by
  let μ := (P:Measure E)
  have r := (measurePreserving_prodAssoc (sample P n) μ μ).symm
  exact (setAt_mp μ j).comp (((setAt_mp μ i).prod (MeasurePreserving.id μ)).comp r)

end HD44
