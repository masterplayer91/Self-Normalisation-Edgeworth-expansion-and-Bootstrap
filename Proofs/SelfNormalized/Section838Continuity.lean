import SelfNormalized.Section838Norm
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}
theorem moving_integral (E:ℝ→Set α) (me:∀s,MeasurableSet (E s))
    (free:∀s,∀ᵐ x ∂μ,∀ᶠ t in 𝓝 s, x ∈ E t ↔ x ∈ E s)
    {g:α→ℝ} (ig:Integrable g μ):
    Continuous (fun s=>∫ x in E s,g x ∂μ):=by
  simp_rw [←integral_indicator (me _)]
  refine continuous_iff_continuousAt.mpr fun s=>continuousAt_of_dominated
    (bound:=fun x=>‖g x‖) (Eventually.of_forall fun t=> (ig.indicator (me t)).aestronglyMeasurable)
    (Eventually.of_forall fun t=>Eventually.of_forall fun x=>?_) ig.norm ?_
  · by_cases h:x∈E t <;> simp [Set.indicator,h]
  · filter_upwards [free s] with x hx
    apply (continuousAt_const (y:=(E s).indicator g x)).congr
    filter_upwards [hx] with t ht
    by_cases h:x ∈ E s
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (ht.mpr h)]
    · have n:=mt ht.mp h
      simp [Set.indicator,h,n]

theorem face_free (law:dataClass P M κ U) (fac:∀i j,(∑a,F i a*F j a)=correl P i j)
    (s:ℝ):∀ᵐ z ∂fitStd p,∀i, correlatedObservation F z i≠s:=by
  let μ:=standardArray p
  let X:=correlatedObservation F
  have xm(j:Fin p):Measurable (fun z=>X z j):=by dsimp only [X,correlatedObservation];fun_prop
  have m(j:Fin p):μ.map (fun z=>X z j)=gaussianReal 0 1:=by
    have d(i:Fin p):(F*F.transpose) i i=1:=(fac i i).trans ((gaussian_class_from_data P law).1 i).2
    have q:=WildCountSupport.ProjectedSandwich.factorLaw_marginal F d j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) (measurable_factor F)] at q
    exact q
  have atom(j:Fin p):∀ᵐ z ∂μ,X z j≠s:=by
    have zp:=Measure.map_apply (μ:=μ) (xm j) (measurableSet_singleton s)
    have null:(gaussianReal 0 1) {s}=0:=gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton s)
    rw [m j,null] at zp
    apply ae_iff.mpr
    simpa only [not_not,Set.preimage,Set.mem_singleton_iff] using zp.symm
  exact ae_all_iff.mpr atom

theorem slab (a:Vec p) (s:ℝ) (free:∀i,a i≠s) :
    ∀ᶠ t in 𝓝 s,∀i,(a i≤t↔a i≤s) ∧ (t≤a i↔s≤a i):=by
  apply eventually_all.mpr
  intro i
  rcases lt_or_gt_of_ne (free i) with h|h
  · filter_upwards [lt_mem_nhds h] with t ht
    simp [ht.le,h.le,not_le.mpr ht,not_le.mpr h]
  · filter_upwards [gt_mem_nhds h] with t ht
    simp [ht.le,h.le,not_le.mpr ht,not_le.mpr h]

theorem cdf_cont (law:dataClass P M κ U) (fac:∀i j,(∑a,F i a*F j a)=correl P i j):
    Continuous (gaussianMaxCDF F):=by
  let E:=fun s:ℝ=>{x|∀i,correlatedObservation F x i≤s}
  have me (s):MeasurableSet (E s):=by
    unfold E;rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i=>measurableSet_le (by unfold correlatedObservation;fun_prop) measurable_const
  have a:=moving_integral E me (μ:=fitStd p) (fun s=>by
    filter_upwards [face_free law fac s] with x hx
    filter_upwards [slab _ s hx] with t ht
    exact forall_congr' (fun i=>(ht i).1)) (integrable_const (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at a
  exact a

def cone (F:Matrix (Fin p) (Fin p) ℝ) (j:Fin k→Fin p) (s:ℝ) :=
    fitFactor (fun i=>F (j i)) ⁻¹' orthant (flatCut s)
theorem cone_cont (law:dataClass P M κ U) (fac:∀i j,(∑a,F i a*F j a)=correl P i j)
    (j:Fin k→Fin p) {g:Vec p→ℝ} (ig:Integrable g (fitStd p)):
    Continuous (fun s=>∫ x in cone F j s,g x ∂fitStd p):=by
  refine moving_integral _ ?_ ?_ ig
  · intro s
    exact (WildOrthantGeometry.orthant_meas _).preimage
      (measurable_factor (fun i=>F (j i)))
  · intro s
    filter_upwards [face_free law fac s] with x hx
    filter_upwards [slab _ s hx] with t ht
    exact forall_congr' (fun i=>(ht (j i)).2)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
