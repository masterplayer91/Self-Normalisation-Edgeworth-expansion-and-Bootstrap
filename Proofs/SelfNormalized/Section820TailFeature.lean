import Theorem43SingleEven

/-! Nine bounded product moments on iid paired rows. The outer index
runs over all original columns. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

def tailPair (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) :
    ProbabilityMeasure (Vec p × ℝ) :=
  ⟨(P:Measure (Vec p)).prod (ν:Measure ℝ), by infer_instance⟩

def tailRows (z:Rows n p × Vec n) : Fin n → Vec p × ℝ := fun i=>(z.1 i,z.2 i)

theorem tail_preserving (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (n:ℕ):
    MeasurePreserving tailRows ((sample P n).prod (sample ν n)) (sample (tailPair P ν) n):=by
  have b:=measurePreserving_arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
    (fun _=>(P:Measure (Vec p))) (fun _=>(ν:Measure ℝ))
  exact b.symm (MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n))

def tailFeature (K:ℝ) (j:Fin p) (a b:Fin 3) (z:Vec p × ℝ) :=
  affineFeature K a (z.1 j) * affineFeature K b z.2

theorem tailFeature_meas (K:ℝ) (j:Fin p) (a b:Fin 3) :
    Measurable (tailFeature K j a b):=
  ((affineFeature_measurable K a).comp ((measurable_pi_apply j).comp measurable_fst)).mul
    ((affineFeature_measurable K b).comp measurable_snd)

theorem tailFeature_cap (ko:1≤K) (j:Fin p) (a b:Fin 3) (z:Vec p × ℝ) :
    |tailFeature K j a b z|≤K^4:=by
  rw [tailFeature,abs_mul]
  exact (mul_le_mul (affineFeature_cap ko a _) (affineFeature_cap ko b _)
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

def tailTarget (a:Fin 3) : ℝ := if a=1 then 0 else 1

theorem tailFeature_bias (wt:weightClass ν B) (data:dataClass P M κ U)
    (ko:1≤K) (bk:B≤K) (j:Fin p) (a b:Fin 3):
    |(∫z, tailFeature K j a b z ∂(tailPair P ν:Measure (Vec p × ℝ)))-
      tailTarget a*tailTarget b| ≤ M/K^2:=by
  have e1:(∫x:Vec p,(x j)^a.val ∂(P:Measure (Vec p)))=tailTarget a:=by
    fin_cases a <;> norm_num [tailTarget, (data.1 j).1,(data.1 j).2.1]
  have e2:(∫w,affineFeature K b w ∂(ν:Measure ℝ))=tailTarget b:=by
    have h:(∫w,affineFeature K b w ∂(ν:Measure ℝ))=(∫w,w^b.val ∂(ν:Measure ℝ)):=by
      apply integral_congr_ae
      filter_upwards [wt.2.2] with w hw
      simp only [affineFeature,if_pos (hw.trans bk)]
    rw [h]; fin_cases b <;> norm_num [tailTarget,wt.1,wt.2.1]
  have z:=affineFeature_bias P j a ko (data.1 j).2.2.1 (data.1 j).2.2.2
  rw [e1] at z
  have prod:(∫z,tailFeature K j a b z ∂(tailPair P ν:Measure (Vec p × ℝ)))=
      (∫x:Vec p,affineFeature K a (x j) ∂(P:Measure (Vec p)))*
        (∫w,affineFeature K b w ∂(ν:Measure ℝ)):=
    integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=(ν:Measure ℝ))
      (fun x=>affineFeature K a (x j)) (affineFeature K b)
  rw [prod,e2,←sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by unfold tailTarget;split <;>norm_num)).trans z

def tailBad (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (K:ℝ) (n:ℕ):
    Set (Fin n → Vec p × ℝ):=
  ⋃q:Fin p × Fin 3 × Fin 3,
    {x|1/16 ≤ |blockAverage univ (tailFeature K q.1 q.2.1 q.2.2) x -
      ∫y,tailFeature K q.1 q.2.1 q.2.2 y ∂(tailPair P ν:Measure (Vec p × ℝ))|}

theorem tailBad_meas (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (K:ℝ) (n:ℕ):
    MeasurableSet (tailBad P ν K n):=by
  apply MeasurableSet.iUnion; intro q
  apply measurableSet_le measurable_const
  refine Measurable.abs (Measurable.sub ?_ measurable_const)
  exact (Finset.measurable_sum univ (fun i _=>
    (tailFeature_meas K q.1 q.2.1 q.2.2).comp (measurable_pi_apply i))).div_const _

theorem tailBad_prob [NeZero n] (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (ko:1≤K):
    (sample (tailPair P ν) n).real (tailBad P ν K n) ≤
    18*p*exp (-(n:ℝ)*(1/16:ℝ)^2/(16*(K^4)^2)):=by
  have kp:=zero_lt_one.trans_le ko
  let t:=2*exp (-(n:ℝ)*(1/16:ℝ)^2/(16*(K^4)^2))
  unfold tailBad
  refine (measureReal_iUnion_fintype_le ..).trans ?_
  have each(q:Fin p × Fin 3 × Fin 3):_≤t:=bounded_iid_average_tail (tailPair P ν) (n:=n)
    (tailFeature K q.1 q.2.1 q.2.2) (tailFeature_meas ..) (by positivity : 0<K^4)
    (tailFeature_cap ko q.1 q.2.1 q.2.2) (by norm_num:0<(1:ℝ)/16) (by linarith only [one_le_pow₀ (n:=4) ko])
  exact (sum_le_sum (s:=univ) fun q _=>each q).trans_eq (by
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    unfold t;push_cast;ring)


end OrdinaryWildThreeHalves.EvenFit.One
end
