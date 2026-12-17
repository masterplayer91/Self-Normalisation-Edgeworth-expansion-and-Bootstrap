import SelfNormalized.Section820Spike
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

variable {M₆ C:ℝ}

theorem spike_mark [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    (an:0≤M₆) (cp:0<c) (cu:c≤1/2) (ru:rate n p≤1)
    (fi:Integrable (fun y=>y j^6) (P:Measure (Vec p)))
    (six:(∫y,y j^6 ∂(P:Measure (Vec p)))≤M₆) (L:ℝ):
    (sample P n).real {x|amplify L x∈omittedColumn c j} ≤ price6 n p (L^6*M₆) c:=by
  let Z:Vec p→ℝ:=fun _=>0
  have xi:Integrable (fun y=>(L*y j)^6) (P:Measure (Vec p)):=by
    simp_rw [mul_pow];exact fi.const_mul _
  have m:(∫y,(L*y j)^6 ∂(P:Measure (Vec p)))≤L^6*M₆:=by
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left six (by positivity)
  have e:=random_center_deletion6 (n:=n) (p:=p) P (fun y=>L*y j) Z Z
    (by fun_prop) measurable_const measurable_const (fun _=>0) measurable_const 0 cp cu ru xi m
  have u:affineLeaveTwoTail P n Z Z 0≤1:=by
    unfold affineLeaveTwoTail
    apply Finset.sup'_le;intro I _
    split_ifs
    · letI:IsProbabilityMeasure (Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure (Vec p))):=
        Measure.pi.instIsProbabilityMeasure _
      exact measureReal_le_one
    · exact zero_le_one
  have r:=e.trans (mul_le_mul_of_nonneg_left u (show 0≤price6 n p (L^6*M₆) c by unfold price6;positivity))
  rw [mul_one] at r
  refine le_trans (measureReal_mono ?_) r
  intro x h
  exact ⟨h,sq_nonneg _⟩

theorem spike_change {α:Type} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (g:α→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤C) (n:ℕ)
    {E:Set (Fin n→α)} (em:MeasurableSet E):
    let f:=fun x:Fin n→α=>exp (∑i,g (x i))
    Integrable f (sample P n) ∧
    (∫x in E,f x ∂sample P n)=(∫x,exp (g x) ∂(P:Measure α))^n*
      (sample (rowTilt P g gm cap) n).real E:=by
  intro f
  let μ:Measure α:=P
  let Z:=∫x,exp (g x) ∂μ
  let ms:∀_:Fin n,MeasureSpace α:=fun _=>⟨μ⟩
  have factor : (∫x,exp (∑i,g (x i)) ∂sample P n)=Z^n:=by
    simp_rw [Real.exp_sum]
    have h:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>α)
      (fun _ x=>exp (g x)) ms (fun _=>inferInstanceAs (SigmaFinite μ))
    change (∫x,∏i,exp (g (x i)) ∂sample P n) = ∏_:Fin n,Z at h
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  have fi:Integrable f (sample P n):=by
    have fm:Measurable f:=by unfold f; fun_prop
    apply (integrable_const (exp (n*C))).mono' fm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((sum_le_sum (s:=univ) (fun i _=>(le_abs_self _).trans
       (cap (x i)))).trans_eq (by simp))
  have zp:0<Z^n:=factor ▸ integral_exp_pos (f:=fun x:Fin n→α=>∑i,g (x i)) fi
  refine ⟨fi,?_⟩
  have t:0≤∫x in E,f x ∂sample P n:=integral_nonneg fun _=>exp_nonneg _
  rw [←sample_tilt_eq,Measure.real,tilted_apply_eq_ofReal_integral' _ em,integral_div,factor]
  change _=Z^n*(ENNReal.ofReal ((∫x in E,f x ∂sample P n)/Z^n)).toReal
  rw [ENNReal.toReal_ofReal (div_nonneg t zp.le),mul_div_cancel₀ _ zp.ne']

end OrdinaryWildThreeHalves.EvenFit.One
