import IndependentLocalization
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set
open scoped BigOperators

def intervalBudget (p:ℕ)(U F:ℝ):ℝ:=2*(U+(p:ℝ)*F)

theorem twoEndpoints {p:ℕ}(hp:0<p){q u v w F:ℝ}(q0:0≤q)(q6:q≤6)(hu:0≤u)(hv:0≤v)(hw:0≤w)(f0:0≤F)
    (e:ℝ→ℝ)(h:∀x,|e x|≤rowBudget q u v w x*Gtail x+F)(a b:ℝ):
    |e b-e a|≤ intervalBudget p (logBudget p q u v w) F*(1-(gaussianCdf b-gaussianCdf a)+(p:ℝ)⁻¹):=by
  have lb0:0≤logBudget p q u v w:=by
    have el:0≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
    unfold logBudget;positivity
  have L:=weightLocalized hp (x:=a) q0 q6 hu hv hw (min_le_left (gaussianCdf a) _)
  have R:=weightLocalized hp (x:=b) q0 q6 hu hv hw (min_le_right (gaussianCdf b) (1-gaussianCdf b))
  have l:|e a|≤logBudget p q u v w*(gaussianCdf a+(p:ℝ)⁻¹)+F:=(h a).trans (add_le_add_right L _)
  have r:|e b|≤logBudget p q u v w*(1-gaussianCdf b+(p:ℝ)⁻¹)+F:=(h b).trans (add_le_add_right R _)
  have S:0≤1-(gaussianCdf b-gaussianCdf a):=by linarith [(GcdfUnit b).2,(GcdfUnit a).1]
  have hp0:0<(p:ℝ):=by exact_mod_cast hp
  have T:(p:ℝ)*F*(p:ℝ)⁻¹=F:=by field_simp
  have hN:=mul_nonneg lb0 S
  have hP:=mul_nonneg (mul_nonneg hp0.le f0) S
  apply (abs_sub _ _).trans ((add_le_add r l).trans _)
  unfold intervalBudget;nlinarith

theorem independentFromLocalScalar {n p:ℕ}(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P)
    {κ K q M:ℝ}(hk:0<κ)(hK:0<K)(hq:3≤q)(q6:q≤6)(mom:momentBound P q M)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    {u v w H:ℝ}(hu:0≤u)(hv:0≤v)(hw:0≤w)(hH:0≤H)
    (small:rowBudget q u v w H≤1)
    (sk:∀j,exp 2*(√(n:ℝ))⁻¹*|∫t:ℝ,t^3 ∂μ j|≤w)
    (smallA:intervalBudget p (logBudget p q u v w) (remoteFloor w H)≤1/2)
    (scalar:∀(i:Fin p)(x:ℝ),|x|≤H→
      |Fcdf n (μ i) x-gaussianCdf x-(√(n:ℝ))⁻¹*skewFace (∫t:ℝ,t^3 ∂μ i) x|≤
        rowBudget q u v 0 x*Gtail x):
    ∀B:Set (Vec p),isRectangle B→|rectangleMass P n B-expansion P A B 2 n|≤
      16*exp 2*(intervalBudget p (logBudget p q u v 0) (remoteFloor w H)+
        (intervalBudget p (logBudget p q u v w) (remoteFloor w H))^2):=by
  have hF:0≤remoteFloor w H:=by unfold remoteFloor;positivity
  have l0:0≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have budget (t:ℝ)(ht:0≤t):0≤ intervalBudget p (logBudget p q u v t) (remoteFloor w H):=by
    unfold intervalBudget logBudget;positivity
  apply scalarIntervalsToLaw hp P A μ pop std hk hK hq mom sp fac (budget _ hw) smallA (budget _ le_rfl)
  intro i a b ab
  let γ:=∫t:ℝ,t^3 ∂μ i
  let D:=fun x=> (√(n:ℝ))⁻¹*skewFace γ x
  have hD (x:ℝ):|D x|≤w*(1+|x|)^3*Gtail x:=by
    have s:=(mul_le_mul_of_nonneg_left (smallFace γ x) (inv_nonneg.mpr (sqrt_nonneg (n:ℝ))))
    have t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sk i) (show 0≤(1+|x|)^3 by positivity)) (GtailNonneg x)
    simp only [D,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg (n:ℝ)))]
    exact s.trans (by convert t using 1 <;> dsimp only [γ] <;> ring)
  have glob:=localToGlobal (Fcdf n (μ i)) D (FcdfMono _ _) (FcdfUnit _ _) hu hv hw hH small hD (scalar i)
  have e1:=twoEndpoints hp (by linarith : 0≤q) q6 hu hv hw hF
    (fun x=>Fcdf n (μ i) x-gaussianCdf x) (fun x=>(glob x).1) a b
  have e2:=twoEndpoints hp (by linarith : 0≤q) q6 hu hv (by norm_num : 0≤(0:ℝ)) hF
    (fun x=>Fcdf n (μ i) x-gaussianCdf x-D x) (fun x=>(glob x).2) a b
  have g:gMass (Ioc a b) 0=gaussianCdf b-gaussianCdf a:=by rw [iocShift a b 0 ab];simp [face]
  simp only [g,intervalFcdf _ _ _ ab]
  constructor
  · apply e1.trans_eq';congr 1;ring
  · apply e2.trans_eq';congr 1;dsimp [D,γ];ring

end SelfNormalized.IndependentExpansion
