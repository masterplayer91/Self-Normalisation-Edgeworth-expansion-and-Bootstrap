import SelfNormalized.Section818LinearResult

/-! Rowwise and averaged second moment bounds for fixed Gram scores.
The matrix is arbitrary and deterministic. No conditioning on a
data-dependent selected matrix is used. -/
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


open SelfNormalized.EmpiricalMarks (meanMark iid_mark_mean_square)
variable {P:ProbabilityMeasure (Vec p)}

theorem contraction_cauchy (H D:Table p):
    contraction H D ^ 2 ≤ (∑i,∑j,|H i j|)*(∑i,∑j,|H i j| *(D i j)^2) := by
  let h := fun j:Fin p × Fin p => H j.1 j.2
  let d := fun j:Fin p × Fin p => D j.1 j.2
  have e : contraction H D = ∑j,h j*d j := by rw [Fintype.sum_prod_type];rfl
  have f := sum_mul_sq_le_sq_mul_sq univ (fun j=>√|h j|) (fun j=>√|h j| *|d j|)
  have z (j:Fin p × Fin p) : √|h j| *(√|h j| *|d j|) = |h j*d j| := by
    rw [←mul_assoc,Real.mul_self_sqrt (abs_nonneg _),abs_mul]
  simp only [z,mul_pow,sq_sqrt (abs_nonneg _),sq_abs] at f
  rw [e,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs ..) 2).trans (f.trans_eq ?_)
  simp only [Fintype.sum_prod_type,h,d]

theorem gram_entry_charge (data:dataClass P M κ U) (j l:Fin p):
    Charge (P:Measure (Vec p)) (fun y=>(y j*y l-pop id P j l)^2) M := by
  let f:=fun y:Vec p=>y j*y l
  let m:=pop id P j l
  let μ:Measure (Vec p):=P
  have fm:Measurable f:=(measurable_pi_apply _).mul (measurable_pi_apply _)
  obtain ⟨fi,si,bd⟩:=cross_int data j l
  have fi':Integrable f μ:=fi
  have si':Integrable (fun x=>f x^2) μ:=si
  refine ⟨(fm.sub_const _).pow_const 2,fun _=>sq_nonneg _,?_,?_⟩
  · simp only [sub_sq]
    exact (si'.sub ((fi'.const_mul (2:ℝ)).mul_const _)).add (integrable_const _)
  · change (∫y,(f y-m)^2 ∂μ)≤M
    simp only [sub_sq]
    erw [integral_add (si'.sub ((fi'.const_mul (2:ℝ)).mul_const m)) (integrable_const _),
      integral_sub si' ((fi'.const_mul (2:ℝ)).mul_const m),integral_mul_const,integral_const_mul]
    change (∫y,f y^2 ∂μ)-2*m*m+(∫_:Vec p,m^2 ∂μ)≤M
    have eq:(∫_:Vec p,m^2 ∂μ)=m^2:=by simp [μ]
    rw [eq]
    change (∫y,f y^2 ∂μ)≤M at bd
    nlinarith only [bd,sq_nonneg m]

theorem gram_score_meas (P:ProbabilityMeasure (Vec p)) (H:Table p):
    Measurable (gramScore H P) := by
  change Measurable (fun y:Vec p => ∑ i,∑j,H i j*(y i*y j-pop id P i j))
  fun_prop

theorem gram_score_charge (data:dataClass P M κ U) (H:Table p):
    Charge (P:Measure (Vec p)) (fun y=>gramScore H P y ^ 2)
      (M*(∑i,∑j,|H i j|)^2) := by
  let f := fun (i j:Fin p) (y:Vec p)=> |H i j| *(y i*y j-pop id P i j)^2
  let g := fun (y:Vec p)=> ∑i,∑j,f i j y
  let W := ∑i,∑j,|H i j|
  have wn:0≤W:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _
  have cost (i j) : Charge (P:Measure (Vec p)) (f i j) (|H i j| *M) :=
    (gram_entry_charge data i j).mul (abs_nonneg _)
  have ai (i):Integrable (fun y=>∑j,f i j y) (P:Measure (Vec p)):=
    integrable_finset_sum _ fun j _=>(cost i j).int
  have ag:Integrable g (P:Measure (Vec p)):=integrable_finset_sum _ fun i _=>ai i
  have h (y:Vec p): gramScore H P y ^ 2 ≤ W*g y:=contraction_cauchy H _
  have fm:= (gram_score_meas P H).pow_const 2
  have fi:Integrable (fun y=>gramScore H P y ^ 2) (P:Measure (Vec p)):=by
    refine (ag.const_mul W).mono' fm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h y
  refine ⟨fm,fun _=>sq_nonneg _,fi,(integral_mono fi (ag.const_mul W) h).trans ?_⟩
  rw [integral_const_mul]
  have gbd : (∫ y,g y ∂(P:Measure (Vec p)))≤W*M:=by
    unfold g W
    rw [integral_finset_sum _ fun i _=>ai i,sum_mul]
    apply sum_le_sum;intro i _
    rw [integral_finset_sum _ fun j _=>(cost i j).int,sum_mul]
    exact sum_le_sum fun j _=>(cost i j).est
  exact (mul_le_mul_of_nonneg_left gbd wn).trans_eq (by unfold W;ring)

theorem gram_diff_charge [NeZero n] (data:dataClass P M κ U) (H:Table p):
    Charge (sample P n) (fun x=>contraction H (gramDiff P x) ^ 2)
      (M*(∑i,∑j,|H i j|)^2/n) := by
  have c := gram_score_charge data H
  have fm := gram_score_meas P H
  have f2 := (memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr c.int
  obtain ⟨fi,e⟩:=iid_mark_mean_square (P:Measure (Vec p)) n (NeZero.pos n)
    (gramScore H P) fm f2 (centered_score data H).2
  have identity (x:Rows n p):contraction H (gramDiff P x) = meanMark (gramScore H P) x := by
    rw [apply_rowwise,meanMark,div_eq_inv_mul];rfl
  simp_rw [identity]
  refine ⟨?_,fun _=>sq_nonneg _,fi,e.le.trans (div_le_div_of_nonneg_right c.est (Nat.cast_nonneg _))⟩
  unfold meanMark
  fun_prop
end OrdinaryWildThreeHalves.EvenFit
end
