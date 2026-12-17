import PopulationFromRetained
import PopulationDeletion

noncomputable section
namespace SelfNormalized.DeletionGeometry
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample ExitSectors FaceDeletion

open scoped BigOperators Topology

/-- Face predicate after reorientation toward the positive absolute threshold. -/
def pred (strict keep:Bool) (t:ℝ):Set ℝ:={x|if keep then WildFourier.face strict t x else ¬WildFourier.face strict t x}

def cut {p} {I:Fin p→Set ℝ} (e:∀j,Ends (I j)) (i: Fin p×Bool):ℝ:=
   if i.2 then -(e i.1).lo else (e i.1).hi

def strict0 {p} {I:Fin p→Set ℝ} (e:∀j,Ends (I j)) (i:Fin p×Bool):Bool:=
   if i.2 then (e i.1).loStrict else (e i.1).hiStrict

def orient (old:Bool) (t:ℝ):Bool:=if t<0 then !old else old

def boundaryChoice (strict:Bool) (t:ℝ):Bool:=if t<0 then !strict else strict

theorem reorient (old strict:Bool) (t x:ℝ):
    ¬WildFourier.face strict t (signed old x) ↔
      signed (orient old t) x∈pred (boundaryChoice strict t) (decide (t<0)) |t| := by
  by_cases neg:t<0
  · cases old <;> cases strict <;> simp [pred,boundaryChoice,orient,WildFourier.face,signed,neg,abs_of_neg neg] <;> constructor <;> intro h <;> linarith
  · cases old <;> cases strict <;> simp [pred,boundaryChoice,orient,WildFourier.face,signed,neg,abs_of_nonneg (le_of_not_gt neg)]

theorem pred_meas (s k:Bool) (t:ℝ):MeasurableSet (pred s k t):=by
  have a : MeasurableSet {x:ℝ | WildFourier.face s t x}:=by
    cases s
    · exact measurableSet_le measurable_const measurable_id
    · exact measurableSet_lt measurable_const measurable_id
  cases k with
  | false=>exact a.compl
  | true=>exact a

theorem pred_stable (s k:Bool) (t:ℝ) (x y:ℝ) (hx:x<t) (hy:y<t):x∈pred s k t ↔ y∈pred s k t:=by
  cases s <;>cases k <;> simp [pred,WildFourier.face,hx,hy,hx.le,hy.le,not_lt_of_ge hx.le,not_lt_of_ge hy.le,not_le_of_gt hx,not_le_of_gt hy]

theorem representation {p} {I:Fin p→Set ℝ} (e:∀j,Ends (I j)) (x:Vec p):
    x∈box I ↔ ∀i:Fin p×Bool, signed (orient i.2 (cut e i)) (x i.1)∈
      pred (boundaryChoice (strict0 e i) (cut e i)) (decide (cut e i<0)) |cut e i| := by
  simp_rw [←reorient];constructor
  · intro h i;have ok:=not_not_intro (h i.1)
    rw [(e i.1).outside,not_or] at ok
    cases b:i.2 <;> simp [cut,strict0,signed,b,ok.1,ok.2]
  · intro h j;by_contra no
    rcases ((e j).outside _).mp no with out|out
    · exact h (j,true) out
    · exact h (j,false) out

private theorem geometric_budget {p} (G:Weights p) (v:Fin p→ℝ) {K D : ℝ} (Kp:0<K)
    (probs:∀j,0≤v j ∧ v j≤1) (count:CountHolder G v K) (ret:exp (-(4*D))≤G ∅):
    (∑j,v j)≤4*K*D := by
  have ub : (∏j,(1-v j)^(K⁻¹))≤exp (-(∑j,v j)/K):=by
    rw [←Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]
    apply Finset.prod_le_prod (fun j _=>rpow_nonneg (sub_nonneg.mpr (probs j).2) _)
    intro j _
    rw [div_eq_mul_inv,Real.exp_mul]
    apply rpow_le_rpow (sub_nonneg.mpr (probs j).2) _ (inv_nonneg.mpr Kp.le)
    linarith [add_one_le_exp (-v j)]
  have le:=exp_le_exp.mp ((ret.trans count.zeroCount).trans ub)
  have := (le_div_iff₀ Kp).mp le
  linarith

theorem gaussian_marginal {p} (A:mat p) (diag:∀j,(A*A.transpose) j j=1) (i:Fin p) (b:Bool):
    (standardArray p).map (fun g=>signed b (correlatedObservation A g i))=gaussianReal 0 1 := by
  have mg : Measurable (correlatedObservation A):=by unfold correlatedObservation;fun_prop
  have basic := ProjectedSandwich.factorLaw_marginal A diag i
  rw [ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply i) (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at basic
  change (standardArray p).map (fun g=>correlatedObservation A g i)=gaussianReal 0 1 at basic
  cases b with
  | false=>exact basic
  | true=>
    change (standardArray p).map ((fun x:ℝ=> -x) ∘ (fun g=>correlatedObservation A g i))=gaussianReal 0 1
    have meas : Measurable (fun g=>correlatedObservation A g i):=(measurable_pi_apply i).comp mg
    rw [←Measure.map_map measurable_neg meas,basic]
    convert gaussianReal_map_const_mul (μ:=0) (v:=1) (-1) using 1 <;> norm_num

/-- A central or outward facing boundary always costs at most the true exit probability in its coordinate.
This uses the standardized Gaussian marginal, but does not require the sample to be atomless. -/
theorem face_budget {p} (A:mat p) (diag:∀j,(A*A.transpose) j j=1) {I:Fin p→Set ℝ} (e:∀j,Ends (I j))
    (ord:∀j,(I j).OrdConnected) (i:Fin p×Bool):
    Deletion.gaussianTail |cut e i|≤ intersection (gaussianWeight A I) {i.1} := by
  let μ:=standardArray p
  let G:=gaussianWeight A I
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  have mg:Measurable (correlatedObservation A):=by unfold correlatedObservation;fun_prop
  have ms:Measurable (fun g:Vec p=>signed i.2 (correlatedObservation A g i.1)):=by
    cases b:i.2 <;> simp [signed,b] <;> fun_prop
  have mB:=fun T=>(measurable_pattern I (fun j=>(ord j).measurableSet) T).preimage mg
  rw [gaussianWeight,atoms_intersection _ _ mB,Deletion.gaussianTail,←gaussian_marginal A diag i.1 i.2, map_measureReal_apply ms measurableSet_Ioi]
  apply measureReal_mono _ (measure_ne_top _ _);intro g hg
  change |cut e i|<signed i.2 (correlatedObservation A g i.1) at hg
  simp only [singleton_subset_iff,violations,exitPattern,mem_filter,mem_univ,true_and,Set.mem_compl_iff]
  apply ((e i.1).outside _).mpr
  have lt':cut e i<signed i.2 (correlatedObservation A g i.1):=(le_abs_self _).trans_lt hg
  cases b:i.2
  · right;simp [cut,signed,b] at lt';unfold WildFourier.face;split <;> linarith
  · left;simp [cut,signed,b] at lt';unfold WildFourier.face;split <;> linarith

/-- Complete geometric input to scalar deletion on each retained rectangle.
Inequalities may be strict or weak, and complements are allowed. The loss from
bounding the two boundary costs separately is an explicit factor 2. -/
theorem retained_faces {p} (P:RowLaw p) (A:mat p) {I:Fin p→Set ℝ} {D H κ K:ℝ}
    (hp:0<p) (Kp:0<K) (std:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (ord:∀j,(I j).OrdConnected)
    (Hn:0≤H) (ib:∀j,I j⊆Set.Icc (-H) H) (ret:(exp (1-D))^4≤gaussianBoundary A (box I) 0):
    ∃(sg strict keep:Fin p×Bool→Bool) (t:Fin p×Bool→ℝ),
      (∀i,0≤t i ∧ t i≤H) ∧ (∀i,MeasurableSet (pred (strict i) (keep i) (t i))) ∧
      (∀x:Vec p,x∈box I ↔ ∀i,signed (sg i) (x i.1)∈pred (strict i) (keep i) (t i)) ∧
      (∀i,∀y<t i,∀z<t i,y∈pred (strict i) (keep i) (t i) ↔ z∈pred (strict i) (keep i) (t i)) ∧
      (∑i,Deletion.gaussianTail (t i))≤(8*K)*D := by
  choose e eb using fun j=>bounded_ends (ord j) Hn (ib j)
  refine ⟨fun i=>orient i.2 (cut e i),fun i=>boundaryChoice (strict0 e i) (cut e i),fun i=>decide (cut e i<0),
    fun i=>|cut e i|,?_,fun i=>pred_meas ..,representation e,fun i y hy z hz=>pred_stable _ _ _ _ _ hy hz,?_⟩
  · intro i;refine ⟨abs_nonneg _,?_⟩
    cases b:i.2
    · simpa [cut,b] using (eb i.1).2
    · simpa [cut,b] using (eb i.1).1
  · let G:=gaussianWeight A I
    let v:=fun j=>intersection G {j}
    have holder:CountHolder G v K:=by
      cases p with
      | zero=>omega
      | succ p=>exact GaussianCountClosure.countHolder_intervals P A Kp std sp fac I ord (fun j=>(ord j).measurableSet)
    have diag(j):(A*A.transpose) j j=1:=by rw [Matrix.mul_apply];exact (fac j j).trans (std j).2
    have mg:Measurable (correlatedObservation A):=by unfold correlatedObservation;fun_prop
    letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
    have vprob (j):0≤v j ∧ v j≤1:=by
      dsimp [v,G,gaussianWeight]
      rw [atoms_intersection _ _ (fun T=>(measurable_pattern I (fun i=>(ord i).measurableSet) T).preimage mg)]
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    have retained:exp (-(4*D))≤G ∅:=by
      rw [show G ∅=gaussianBoundary A (box I) 0 from gaussian_zero ..]
      apply le_trans _ ret;rw [←exp_nat_mul];apply exp_le_exp.mpr;norm_num;linarith
    have vb:=geometric_budget G v Kp vprob holder retained
    calc
      (∑i,Deletion.gaussianTail |cut e i|)≤∑i:Fin p×Bool,v i.1:=sum_le_sum fun i _=>face_budget A diag e ord i
      _=2*∑j,v j:=by simp [Fintype.sum_prod_type,Finset.mul_sum,two_mul]
      _≤_:=by linarith
end SelfNormalized.DeletionGeometry
