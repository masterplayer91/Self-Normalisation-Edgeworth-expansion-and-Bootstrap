import FixedMarginals
import FullEndpoint

noncomputable section
namespace SelfNormalized.FixedRectangle
open MeasureTheory Specification Experiments RowCoefficient OperatorCylinder Finset Real PopulationAssembly CylinderDerivative CoarseSample GrowingGaussian ProjectedSandwich

def fixedHeight (M:ℝ)(n:ℕ):=sqrt ((1+log n)/endpointDecay M)

theorem event_Rect {p} (strict:Fin p→Bool)(t:Vec p):isRectangle (event strict t):=by
  let I:Fin p→Set ℝ:=fun j=>if strict j then Set.Ioi (t j) else Set.Ici (t j)
  refine ⟨I,fun j=>?_,?_⟩
  · dsimp [I];split <;> infer_instance
  · ext x;apply forall_congr';intro j
    cases a:strict j <;> simp [I,WildFourier.face,a]

private theorem empty_expansion {p n s}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ){κ K:ℝ}(kp:0<κ)(Kp:0<K)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j):
    expansion P A ∅ s n=0:=by
  obtain ⟨U,V,_,_,E⟩:=OperatorCylinder.actual_expansion_finite_signed P A kp Kp sp fac s n
  simpa using E ∅ MeasurableSet.empty

/-- For fixed dimension all orthant thresholds above C sqrt(1+log n) cost O(1/n).
This bound includes a true sample with atoms and the actual signed coefficient. -/
theorem outer {p n s} (hn:0<n)(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ){κ K q M:ℝ}
    (mq:3≤q)(lo:(s+1:ℕ)≤q)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (std:standardRows P)(mom:momentBound P q M)(sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (w:wScale n p≤1)(str:Fin p→Bool)(t:Vec p)(large:∃i,fixedHeight M n<t i):
    |rectangleMass P n (event str t)-expansion P A (event str t) s n|≤
        (4*p*(1+rareConstant s κ M))/(n:ℝ):=by
  let H:=fixedHeight M n
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have lg:0≤log (n:ℝ):=log_nonneg (by exact_mod_cast hn)
  have ce:=endpointDecay_pos m0
  have hh:0<H:=sqrt_pos.mpr (div_pos (by linarith) ce)
  have hs:H^2=(1+log n)/endpointDecay M:=sq_sqrt (by positivity)
  have me:exp (-endpointDecay M*H^2)≤1/(n:ℝ):=by
    rw [one_div,←exp_log nn,←Real.exp_neg]
    apply exp_le_exp.mpr
    have pr:endpointDecay M*H^2=1+log n:=by rw [hs];field_simp [ce.ne']
    linarith only [pr]
  have se:exp (-H^2/8)≤1/(n:ℝ):=by
    apply le_trans _ me;apply exp_le_exp.mpr
    have small: endpointDecay M≤1/128:=min_le_left ..
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg H),sq_nonneg H]
  let B:=event str t
  have ex:B∩cube H=∅:=by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro x ⟨h,k⟩
    obtain ⟨j,jb⟩:=large
    have jh:=h j
    have g: x j≤H:=(le_abs_self _).trans (k j)
    unfold WildFourier.face at jh;split at jh <;> linarith
  have pop:=sample_rectangle_crop hn P mq m0 mom std hh B
  rw [ex,Set.diff_empty] at pop
  have sgn:=signed_crop_bound hn hp P A lo m0 kp Kp hh.le std mom sp fac (event_Rect str t) w
  change |expansion P A B s n-expansion P A (B∩cube H) s n|≤_ at sgn
  rw [ex,empty_expansion P A kp Kp sp fac,sub_zero] at sgn
  have Z:=rareConstant_nonneg s κ m0
  have e:0≤rectangleMass P n B:=ENNReal.toReal_nonneg
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg e]
  exact (add_le_add (pop.trans (mul_le_mul_of_nonneg_left me (by positivity)))
    (sgn.trans (mul_le_mul_of_nonneg_left se (by positivity)))).trans_eq (by ring)

end SelfNormalized.FixedRectangle
