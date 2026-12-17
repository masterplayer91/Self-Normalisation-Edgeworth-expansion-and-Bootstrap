import SelfNormalized.Section822Laplace
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

theorem paired_int [NeZero n] (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (st:Strip n J h θ s H T B c) :
    Integrable (fun z=>|share J h H T z| *∏j,exp (θ j*trial J s (motion h) z j))
      (bothRows P n) := by
  have q:= (wave_int P hm st 0 (ε:=1) (by norm_num)).add_measure
    (wave_int P hm st 0 (ε:= -1) (by norm_num))
  refine q.norm.congr (ae_of_all _ fun z=>?_ )
  simp [wave,norm_mul,contour,waveArgument,Complex.norm_exp,Complex.re_sum,
    Complex.mul_re,Real.exp_sum]

theorem mixture [NeZero n] (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (st:Strip n J h θ s H T B c) (t:Vec k) :
    let f:=valAt P n θ t J s h H T
    (∫z,wave J h H T s (contour θ t) z ∂bothRows P n) =
      even (f 1^n) (f (-1)^n) := by
  intro f
  let g:=wave (n:=n) J h H T s (contour θ t)
  have fm:Measurable g:=wave_meas n J hm _ _ _ _
  have e(ε:ℝ):(∫z,g z ∂signedRows P n ε) = ((1/2:ℝ):ℂ)*(f ε)^n:=by
    have mi:Measurable (fun x:Rows n p=>(ε,x)):=by fun_prop
    rw [signedRows,integral_map mi.aemeasurable fm.aestronglyMeasurable]
    unfold g
    simp_rw [wave_tensor]
    rw [integral_const_mul,tensor_mean];rfl
  change (∫z,g z ∂(signedRows P n 1+signedRows P n (-1)))=_
  rw [integral_add_measure (wave_int P hm st t (by norm_num)) (wave_int P hm st t (by norm_num)),
    e,e,even]
  push_cast;ring

theorem difference [NeZero n] (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (st:Strip n J h θ s H T B c) (t:Vec k) (A:Fin k→Vec p)
    (fac:∀ j l,(∑ i,A j i*A l i) = pop J P j l) :
    (∫z,(share J h H T z:ℂ)*Complex.exp (∑j,contour θ t j*(trial J s (motion h) z j:ℂ))
      ∂bothRows P n) -
    (∫z,((1:ℝ):ℂ)*Complex.exp (∑j,contour θ t j*(fitFactor A z j:ℂ)) ∂fitStd p) =
    err P n θ t J s h H T := by
  rw [show (fun z:ℝ × Rows n p=>(share J h H T z:ℂ)*Complex.exp
    (∑j,contour θ t j*(trial J s (motion h) z j:ℂ)))=wave J h H T s (contour θ t) by rfl]
  rw [mixture P hm st]
  simp_rw [fit_phase_eq]
  rw [(fit_unit p).transform,fit_pull_core A _ fac]
  simp [err,quad]

end OrdinaryWildThreeHalves.EvenFit.Signed
