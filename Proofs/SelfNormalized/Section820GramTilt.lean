import SelfNormalized.Section820GramCharge

/-! Contraction under a simultaneous crossing tilt. The stronger envelope
version also applies to random coefficients dominated by a fixed table. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)


variable {P:ProbabilityMeasure (Vec p)}

theorem contraction_dominated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (H:Table p) (D:α→Table p)
    (entry:∀i j, Charge μ (fun y=>(D y i j)^2) M)
    (F:α→ℝ) (mf:Measurable F)
    (dom : ∀y,|F y| ≤ ∑i,∑j,|H i j| * |D y i j|):
    Charge μ (fun y=>F y^2) (M*(∑i,∑j,|H i j|)^2) := by
  let f := fun (i j:Fin p) (y:α)=> |H i j| *(D y i j)^2
  let g := fun (y:α)=> ∑i,∑j,f i j y
  let W := ∑i,∑j,|H i j|
  have wn:0≤W:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _
  have cost (i j) : Charge μ (f i j) (|H i j| *M) :=
    (entry i j).mul (abs_nonneg _)
  have ai (i):Integrable (fun y=>∑j,f i j y) μ:=
    integrable_finset_sum _ fun j _=>(cost i j).int
  have ag:Integrable g μ:=integrable_finset_sum _ fun i _=>ai i
  have h (y:α): F y ^ 2 ≤ W*g y:=by
    have b := sq_le_sq.mpr ((dom y).trans (le_abs_self _))
    exact b.trans (contraction_cauchy (fun i j=>|H i j|) (fun i j=>|D y i j|) |>.trans_eq
      (by simp only [W,g,f,abs_abs,sq_abs]))
  have fm := mf.pow_const 2
  have fi:Integrable (fun y=>F y ^ 2) μ:=by
    refine (ag.const_mul W).mono' fm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h y
  refine ⟨fm,fun _=>sq_nonneg _,fi,(integral_mono fi (ag.const_mul W) h).trans ?_⟩
  rw [integral_const_mul]
  have gbd : (∫ y,g y ∂μ)≤W*M:=by
    unfold g W
    rw [integral_finset_sum _ fun i _=>ai i,sum_mul]
    apply sum_le_sum;intro i _
    rw [integral_finset_sum _ fun j _=>(cost i j).int,sum_mul]
    exact sum_le_sum fun j _=>(cost i j).est
  exact (mul_le_mul_of_nonneg_left gbd wn).trans_eq (by unfold W;ring)


theorem gram_abs_tilt [NeZero n] (data:dataClass P M κ U) (H:Table p)
    {hi a L:ℝ} (hp:0≤hi) (acap:|a| *hi≤L) (ℓ:Fin p):
    Charge (tiltedRows P n a hi ℓ)
      (fun x=>(∑i,∑j,|H i j| * |gramDiff P x i j|)^2)
      (varianceCost n M L a * (∑i,∑j,|H i j|)^2) := by
  refine contraction_dominated H (gramDiff P)
    (fun i j=>gram_tilt data id hp acap ℓ i j) _ ?_ ?_
  · simp only [gramDiff,raw,Pi.sub_apply,id_eq];fun_prop
  · intro x
    exact (abs_of_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))).le

theorem gram_diff_tilt [NeZero n] (data:dataClass P M κ U) (H:Table p)
    {hi a L:ℝ} (hp:0≤hi) (acap:|a| *hi≤L) (ℓ:Fin p):
    Charge (tiltedRows P n a hi ℓ)
      (fun x=>contraction H (gramDiff P x)^2)
      (varianceCost n M L a * (∑i,∑j,|H i j|)^2) := by
  refine contraction_dominated H (gramDiff P)
    (fun i j=>gram_tilt data id hp acap ℓ i j) _ ?_ ?_
  · simp only [contraction,gramDiff,raw,Pi.sub_apply,id_eq];fun_prop
  · intro x
    unfold contraction
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>?_ )
    exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun j _=>abs_mul ..)

end OrdinaryWildThreeHalves.EvenFit
end
