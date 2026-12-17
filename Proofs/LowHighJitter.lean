import EmpiricalCenteredBand
open MeasureTheory Real Finset MvPolynomial Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialJitter
open PolynomialBandShift EmpiricalFrequency
variable {p k d:ℕ}

abbrev ph (F:Frame p k d) := liftedPhase (features F)
def cf (F:Frame p k d)(μ:Measure (V p))(t:V k):ℂ := ∫ y,ph F t y ∂μ

theorem cont_phase (F:Frame p k d)(t:V k):Continuous (ph F t):=by
  have c(i:Fin k):Continuous (features F i):=by
    unfold features;simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop
  unfold ph liftedPhase;fun_prop

theorem phase_unit (F:Frame p k d)(t:V k)(x:V p):‖ph F t x‖=1:=
  Complex.norm_exp_ofReal_mul_I _

theorem trans_phase (F:Frame p k d)(t:V k)(a:V p):
    ∃w:ℂ,‖w‖=1 ∧ ∀y:V p,ph F t (y+a)=ph F (shiftFreq F a t) y*w:=by
  let Q:=shift a (polynomial F t)
  let c:=coeff 0 Q
  have rep:=recover F Q ((shift_degree ..).trans (poly_degree ..))
  have val(y:V p):∑i,t i*features F i (y+a)=(∑i,shiftFreq F a t i*features F i y)+c:=by
    rw [←expand_eval,←expand_eval,←shift_eval]
    change eval y Q=eval y (polynomial F (projected F Q))+c
    conv_lhs=>rw [←rep,map_add,eval_C]
  refine ⟨Complex.exp ((c:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I _,fun y=>?_⟩
  dsimp only [ph,liftedPhase];rw [val];push_cast;rw [add_mul,Complex.exp_add]

def dilation (F:Frame p k d)(σ:ℝ)(t:V k):V k := fun i=> t i * σ^(deg (F.ex i))

theorem dilate_monomial (F:Frame p k d)(i:Fin k)(σ:ℝ)(z:V p):
    features F i (σ • z) = σ^(deg (F.ex i))*features F i z:=by
  simp only [features,eval_monomial,one_mul,Finsupp.prod,Finsupp.sum,deg,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]

theorem dilate_phase (F:Frame p k d)(t:V k)(σ:ℝ)(z:V p):
    ph F t (σ • z) = ph F (dilation F σ t) z:=by
  simp only [ph,liftedPhase,dilation,dilate_monomial,mul_assoc]

theorem dilate_lower (F:Frame p k d)(t:V k){σ:ℝ}(sp:0<σ)(su:σ≤1):
    σ^d*‖t‖≤‖dilation F σ t‖:=by
  rw [←le_div_iff₀' (pow_pos sp d)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  apply (le_div_iff₀' (pow_pos sp d)).2
  have kpow:σ^d≤σ^deg (F.ex j):=pow_le_pow_of_le_one sp.le su (F.bound j)
  have H:= (mul_le_mul_of_nonneg_right kpow (norm_nonneg (t j)))
  have eq:σ^deg (F.ex j)*‖t j‖=‖dilation F σ t j‖:=by
    simp only [dilation,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg sp.le _)];ring
  exact H.trans (eq ▸ norm_le_pi_norm (dilation F σ t) j)

theorem cf_trans (F:Frame p k d)(μ:Measure (V p))(t:V k)(a:V p):
    ‖∫ y,ph F t (y+a) ∂μ‖=‖cf F μ (shiftFreq F a t)‖:=by
  obtain ⟨w,hw,h⟩:=trans_phase F t a
  simp_rw [h];rw [integral_mul_const,norm_mul,hw,mul_one];rfl

theorem cf_dilate_trans (F:Frame p k d)(μ:Measure (V p))(t:V k)(a:V p)(σ:ℝ):
    ‖∫ y,ph F t (a+σ • y) ∂μ‖=‖cf F μ (dilation F σ (shiftFreq F a t))‖:=by
  obtain ⟨w,hw,h⟩:=trans_phase F t a
  simp_rw [add_comm a,h,dilate_phase]
  rw [integral_mul_const,norm_mul,hw,mul_one];rfl

end SelfNormalized.PolynomialJitter
