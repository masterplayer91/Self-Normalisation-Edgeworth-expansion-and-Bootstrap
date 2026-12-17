import CubeSubsetEnumeration
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments ShiftedInversion

theorem absolute_event_raw {p n:ℕ}[NeZero p]{Ω:Type*}(X:Ω→V p){h t:ℝ}(hp:0<h)(tp:0≤t)(x:Fin n→Ω):
    maximum .absolute (fun i=>X (x i))≤t ↔ ∀j,|trialNumerator h X x j|≤trialThreshold h t X x j:=by
  rw [maximum_le_iff];apply forall_congr';intro j
  let D:=∑i,(X (x i) j)^2
  let v:=∑i,X (x i) j
  have dn:0≤D:=sum_nonneg (fun _ _=>sq_nonneg _)
  change |v/sqrt D|≤t ↔ |h*v|≤t*sqrt (h^2*D)
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),abs_mul,abs_of_pos hp,sqrt_mul (sq_nonneg h),sqrt_sq hp.le]
  by_cases dz:D=0
  · have x0(i:Fin n):X (x i) j=0:=by
      have z:(X (x i) j)^2≤D:=single_le_sum (fun l _=>sq_nonneg (X (x l) j)) (mem_univ i)
      rw [dz] at z;nlinarith only [z,sq_nonneg (X (x i) j)]
    have v0:v=0:=sum_eq_zero (fun i _=>x0 i)
    simp [dz,v0,tp]
  · rw [div_le_iff₀ (sqrt_pos.mpr (lt_of_le_of_ne dn (Ne.symm dz))),show t*(h*sqrt D)=h*(t*sqrt D) by ring,mul_le_mul_left hp]

theorem array_trial_meas {p n:ℕ}{Ω:Type*}[MeasurableSpace Ω](X:Ω→V p)(xm:Measurable X)(h t:ℝ):
    Measurable (trialNumerator (n:=n) h X) ∧ Measurable (trialThreshold (n:=n) h t X):=by
  constructor
  · apply measurable_pi_lambda;intro j;change Measurable (fun x:Fin n→Ω=>h*∑i,X (x i) j)
    exact (Finset.measurable_sum _ (fun i _=>((measurable_pi_apply j).comp xm).comp (measurable_pi_apply i))).const_mul h
  · apply measurable_pi_lambda;intro j;change Measurable (fun x:Fin n→Ω=>t*sqrt (h^2*∑i,(X (x i) j)^2))
    exact (((Finset.measurable_sum _ (fun i _=>(((measurable_pi_apply j).comp xm).comp (measurable_pi_apply i)).pow_const 2)).const_mul (h^2)).sqrt).const_mul t

theorem cube_gaussian_level {p:ℕ}[NeZero p](A:Matrix (Fin p) (Fin p) ℝ)(t:ℝ):
    (ProjectedSandwich.factorLaw A).real {x:V p|∀j,|x j|≤t}=EmpiricalGaussian.diagonalCdf A true t:=rfl

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.absolute_event_raw
