import EmpiricalGaussianDensity
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)
private theorem abs_exp {a b c:ℝ}(ac:a≤c)(bc:b≤c):
    |exp a-exp b|≤ |a-b| *exp c:=by
  have first (x y:ℝ)(xy:x≤y): exp y-exp x≤(y-x)*exp y:=by
    have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (exp_pos y).le
    rw [←exp_add,sub_add_cancel] at h
    linarith
  rcases le_total a b with ab|ba
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr ab)),abs_of_nonpos (sub_nonpos.mpr ab),neg_sub,neg_sub]
    exact (first _ _ ab).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr bc) (sub_nonneg.mpr ab))
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr ba)),abs_of_nonneg (sub_nonneg.mpr ba)]
    exact (first _ _ ba).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ac) (sub_nonneg.mpr ba))

/-- A uniform total variation bound using relative errors of precision quadratic forms. -/
theorem gaussian_event_variation {p:ℕ}(A D H J:Matrix (Fin p) (Fin p) ℝ)
    (iv:H*(A*A.transpose)=1)(jv:J*(D*D.transpose)=1) {l u ε:ℝ}(lp:0<l)(up:0<u)(ep:0≤ε)
    (lo:∀x,l*qsize x≤bil H x x)(lo':∀x,l*qsize x≤bil J x x)
    (hi:∀x,bil H x x≤u*qsize x)(changeH:∀x,|bil H x x-bil J x x|≤ε*qsize x)
    (S:Set (Vec p))(ms:MeasurableSet S):
    |(factorLaw A).real S-(factorLaw D).real S|≤ (4*mass p (l/2)/(l*mass p u))*ε:=by
  let R:=rad p (l/2)
  let α:=2*ε/l
  have ip:=shape_int H lp lo
  have jp:=shape_int J lp lo'
  have ir:=rad_int p (half_pos lp)
  have ap:0≤α:=by dsimp [α];positivity
  have env (x:Vec p): |shape H x-shape J x|≤α*R x:=by
    let Q:=qsize x
    have qp:0≤Q:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have t:=abs_exp (c:= -(l/2)*Q) (by linarith [lo x] : -(bil H x x)/2≤ -(l/2)*Q)
      (by linarith [lo' x]: -(bil J x x)/2≤ -(l/2)*Q)
    have eq: |-(bil H x x)/2- -(bil J x x)/2|=|bil H x x-bil J x x|/2:=by
      rw [show -(bil H x x)/2- -(bil J x x)/2= -(bil H x x-bil J x x)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num:0<(2:ℝ))]
    rw [eq] at t
    have s:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (changeH x) (by norm_num:0≤(2:ℝ))) (exp_pos (-(l/2)*Q)).le
    have expb: l*Q/4≤exp (l*Q/4):=by linarith [Real.add_one_le_exp (l*Q/4)]
    have mul:=mul_le_mul_of_nonneg_right expb (exp_pos (-(l/2)*Q)).le
    rw [←exp_add,show l*Q/4+ -(l/2)*Q= -(l/2/2)*Q by ring] at mul
    change _ ≤ (2*ε/l)*exp (-(l/2/2)*Q)
    exact t.trans (s.trans ((show ε*Q/2*exp (-(l/2)*Q)=(2*ε/l)*(l*Q/4*exp (-(l/2)*Q)) by field_simp;ring).le.trans (mul_le_mul_of_nonneg_left mul ap)))
  let Z:=∫x,shape H x
  let Z':=∫x,shape J x
  have zp:0<Z:=integral_exp_pos ip
  have zp':0<Z':=integral_exp_pos jp
  have zlo:mass p u≤Z:=by
    apply integral_mono (rad_int p up) ip
    intro x;apply exp_le_exp.mpr;linarith [hi x]
  let E:=α*mass p (l/2)
  have diff (T:Set (Vec p)):
      |(∫x in T,shape H x)-(∫x in T,shape J x)|≤E:=by
    rw [←integral_sub ip.integrableOn jp.integrableOn,←Real.norm_eq_abs]
    have h:=norm_integral_le_integral_norm (μ:=volume.restrict T) (fun x=>shape H x-shape J x)
    apply h.trans
    calc _≤∫x in T,α*R x:=integral_mono (ip.sub jp).norm.integrableOn (ir.const_mul α).integrableOn (fun x=> (Real.norm_eq_abs _).trans_le (env x))
         _≤∫x,α*R x:=setIntegral_le_integral (ir.const_mul α) (ae_of_all _ (fun x=>mul_nonneg ap (exp_pos _).le))
         _=E:=integral_const_mul ..
  let U:=(factorLaw A).real S; let V:=(factorLaw D).real S
  have idA:U*Z=∫x in S,shape H x:=by
    dsimp [U];rw [factorLaw_boundary A S ms,PositiveScalar.gaussianBoundary_precision A H iv S ms]
    exact div_mul_cancel₀ _ zp.ne'
  have idD:V*Z'=∫x in S,shape J x:=by
    dsimp [V];rw [factorLaw_boundary D S ms,PositiveScalar.gaussianBoundary_precision D J jv S ms]
    exact div_mul_cancel₀ _ zp'.ne'
  have V0:0≤V:=ENNReal.toReal_nonneg
  have V1:V≤1:=(measureReal_le_one (μ:=factorLaw D) (s:=S))
  have nz:|Z-Z'|≤E:=by simpa only [Measure.restrict_univ] using diff Set.univ
  have v:|V*(Z-Z')|≤E:=by
    rw [abs_mul,abs_of_nonneg V0]
    exact (mul_le_of_le_one_left (abs_nonneg _) V1).trans nz
  have ss:=diff S;rw [←idA,←idD] at ss
  have bound:|U-V| *Z≤2*E:=by
    rw [←abs_of_pos zp,←abs_mul,show (U-V)*Z=U*Z-V*Z'-V*(Z-Z') by ring]
    linarith only [(abs_sub (U*Z-V*Z') (V*(Z-Z'))).trans (add_le_add ss v)]
  have bw:= (mul_le_mul_of_nonneg_left zlo (abs_nonneg (U-V))).trans bound
  apply ((le_div_iff₀ (mass_pos p up)).2 bw).trans_eq
  dsimp [E,α];ring
end SelfNormalized.EmpiricalGaussian
