import SmoothedLindeberg
import OrdinaryDesmoothing
open MeasureTheory Real Set Function Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification BootstrapInterpolation EmpiricalCalibration

def lowerBox {p:ℕ} (t:Vec p):Set (Vec p):={x|∀j,x j≤t j}
theorem lowerBox_meas {p:ℕ}(t:Vec p):MeasurableSet (lowerBox t):= by
  change MeasurableSet {x:Vec p|∀j,x j≤t j}
  simp_rw [setOf_forall]
  exact MeasurableSet.iInter (fun j=>measurableSet_le (measurable_pi_apply j) measurable_const)
def sums {p:ℕ} (P:Measure (Vec p))(n:ℕ):Measure (Vec p):=
  (Measure.pi (fun _:Fin n=>P)).map (fun z=>∑i,z i)
instance sums_prob {p:ℕ}(P:Measure (Vec p))[IsProbabilityMeasure P](n:ℕ):IsProbabilityMeasure (sums P n):=by
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>P)):=Measure.pi.instIsProbabilityMeasure _
  apply isProbabilityMeasure_map;exact (by fun_prop : Measurable (fun z:Fin n→Vec p=>∑i,z i)).aemeasurable
def cdf {p:ℕ}(P:Measure (Vec p))(t:Vec p):ℝ:=P.real (lowerBox t)

private theorem finite_shell {p:ℕ} (P:Measure (Vec p))[IsProbabilityMeasure P]
    (v t:Vec p)(r:ℝ)(move:∀j,|v j-t j|≤r) :
    |cdf P v-cdf P t|≤∑ j,P.real {x:Vec p|abs (x j-t j)≤r} := by
  let B (j:Fin p):Set (Vec p):={x|abs (x j-t j)≤r}
  have left:lowerBox v⊆lowerBox t ∪ ⋃j,B j:=by
    intro x hx;by_cases good:x∈lowerBox t
    · exact Or.inl good
    · right;change ¬∀j,x j≤t j at good;push_neg at good
      obtain ⟨j,hj⟩:=good
      apply mem_iUnion.2;refine ⟨j,?_⟩
      change |x j-t j|≤r
      rw [abs_of_nonneg (sub_nonneg.mpr hj.le)];linarith only [hx j,(abs_le.1 (move j)).2]
  have right:lowerBox t⊆lowerBox v ∪ ⋃j,B j:=by
    intro x hx;by_cases good:x∈lowerBox v
    · exact Or.inl good
    · right;change ¬∀j,x j≤v j at good;push_neg at good
      obtain ⟨j,hj⟩:=good
      apply mem_iUnion.2;refine ⟨j,?_⟩
      change |x j-t j|≤r
      rw [abs_of_nonpos (sub_nonpos.mpr (hx j))];linarith only [hj,(abs_le.1 (move j)).1]
  have a: cdf P v≤cdf P t+∑j,P.real (B j):=(measureReal_mono left).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le ..) _))
  have b: cdf P t≤cdf P v+∑j,P.real (B j):=(measureReal_mono right).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le ..) _))
  exact abs_le.2 ⟨by linarith only [b],by linarith only [a]⟩

private theorem cdf_integral {p:ℕ}(P:Measure (Vec p))[IsProbabilityMeasure P](t y:Vec p):
    (step P (indicatorTest (lowerBox t) (lowerBox_meas t))).value y=cdf P (t-y):=by
  change (∫z,(lowerBox t).indicator (fun _=>1) (y+z) ∂P)=_
  have test : (fun z=>(lowerBox t).indicator (fun _=>(1:ℝ)) (y+z))=(lowerBox (t-y)).indicator (fun _=>1):=by
    funext z
    have eq:y+z∈lowerBox t ↔ z∈lowerBox (t-y):=by
      apply forall_congr';intro j;change (y j+z j≤t j)↔z j≤t j-y j;constructor <;> intro hj <;> linarith
    by_cases mem:z∈lowerBox (t-y)
    · simp [Set.indicator_of_mem mem,Set.indicator_of_mem (eq.2 mem)]
    · simp [Set.indicator_of_not_mem mem,Set.indicator_of_not_mem (fun h=>mem (eq.1 h))]
  rw [test]
  exact integral_indicator_one (μ:=P) (lowerBox_meas (t-y))

/-- Undo arbitrary independent smoothing once, after comparing the full
sum laws. It is enough to control one-dimensional intervals for each
unperturbed law. -/
theorem remove_common_noise {p:ℕ}(P N:Measure (Vec p))[IsProbabilityMeasure P][IsProbabilityMeasure N]
    (t:Vec p)(inorm:Integrable (fun z:Vec p=>‖z‖) N)
    {L e:ℝ}(strip:∀j x w,0≤w→P.real {z:Vec p|abs (z j-x)≤w}≤L*w+e):
    |cdf P t-(step N (step P (indicatorTest (lowerBox t) (lowerBox_meas t)))).value 0|≤
      p*(L*(∫z:Vec p,‖z‖ ∂N)+e) := by
  let F:=step P (indicatorTest (lowerBox t) (lowerBox_meas t))
  have pt(z:Vec p):|cdf P t-F.value z|≤p*(L*‖z‖+e):=by
    rw [show F.value z=cdf P (t-z) from cdf_integral P t z,abs_sub_comm]
    apply (finite_shell P (t-z) t ‖z‖ (fun j=>by
      change |t j-z j-t j|≤‖z‖
      rw [show t j-z j-t j= -z j by ring,abs_neg];exact norm_le_pi_norm z j)).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>strip j (t j) ‖z‖ (norm_nonneg _))
  change |cdf P t-∫z,F.value (0+z) ∂N|≤_
  simp only [zero_add]
  have eq:(∫_z:Vec p,cdf P t ∂N)=cdf P t:=by simp
  have iv:Integrable F.value N:=F.integrable_comp N measurable_id
  rw [←eq,←integral_sub (integrable_const (cdf P t)) iv]
  have ig:Integrable (fun z:Vec p=>(p:ℝ)*(L*‖z‖+e)) N:=((inorm.const_mul L).add (integrable_const e)).const_mul _
  have est:=norm_integral_le_of_norm_le ig (ae_of_all _ fun z=>show ‖cdf P t-F.value z‖≤_ from pt z)
  rw [Real.norm_eq_abs,integral_const_mul,integral_add (inorm.const_mul L) (integrable_const e),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at est
  exact est

theorem smooth_product_cdf {p:ℕ}(P N:Measure (Vec p))[IsProbabilityMeasure P][IsProbabilityMeasure N]
    (n:ℕ)(t:Vec p):
    (∫z:Fin n→Vec p,(step N (indicatorTest (lowerBox t) (lowerBox_meas t))).value (0+∑i,z i) ∂Measure.pi (fun _=>P))=
      (step N (step (sums P n) (indicatorTest (lowerBox t) (lowerBox_meas t)))).value 0 := by
  let f:=indicatorTest (lowerBox t) (lowerBox_meas t)
  have mp:Measurable (fun z:Fin n→Vec p=>∑i,z i):=by fun_prop
  let v:=step N f
  have eq:(∫z,v.value z ∂sums P n)=∫z:Fin n→Vec p,v.value (∑i,z i) ∂Measure.pi (fun _=>P):= integral_map mp.aemeasurable v.meas.aestronglyMeasurable
  have same:=step_comm (sums P n) N f
  have ss:=congrArg (fun z:Test (Vec p)=>z.value 0) same
  change (∫z,v.value (0+z) ∂sums P n)=_ at ss
  change (∫z:Fin n→Vec p,v.value (0+∑i,z i) ∂Measure.pi (fun _=>P))=_
  simp only [zero_add] at ss ⊢
  exact eq.symm.trans ss
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.remove_common_noise
