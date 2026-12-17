import GenuineFittedCube
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]

theorem radial_cauchy (μ:Measure Ω)[IsProbabilityMeasure μ](r:Ω→ℝ){K:ℝ}
    (kp:0<K)(ir:∀j:ℕ,Integrable (fun z=>r z^j) μ)(e2:(∫z,r z^2 ∂μ)≤K):
    (∫z,r z^3 ∂μ)^2≤K*(∫z,r z^4 ∂μ):=by
  let s:=∫z,r z^3 ∂μ;let a:=s/K
  have id(z):(r z^2-a*r z)^2=r z^4-2*a*r z^3+a^2*r z^2:=by ring
  have q:=integral_nonneg (μ:=μ) (fun z=>sq_nonneg (r z^2-a*r z))
  simp_rw [id] at q
  rw [integral_add (f:=fun w=>r w^4-2*a*r w^3) (g:=fun w=>a^2*r w^2) ((ir 4).sub ((ir 3).const_mul _)) ((ir 2).const_mul _),integral_sub (ir 4) ((ir 3).const_mul _),integral_const_mul,integral_const_mul] at q
  change 0≤(∫z,r z^4 ∂μ)-2*a*s+a^2*(∫z,r z^2 ∂μ) at q
  have bd:=mul_le_mul_of_nonneg_left e2 (sq_nonneg a)
  have eq:a*K=s:=by dsimp only [a];exact div_mul_cancel₀ _ kp.ne'
  have w:=mul_le_mul_of_nonneg_right (show 0≤(∫z,r z^4 ∂μ)-2*a*s+a^2*K by linarith only [q,bd]) kp.le
  change s^2≤_
  rw [←eq] at w ⊢
  nlinarith only [w]

def covRemainder (X B Q:Ω→Vec p)(h:ℝ)(i j:Fin p)(w:Ω):ℝ:=
    B w i*B w j-X w i*X w j+h*(X w i*Q w j+Q w i*X w j)
def cubicRemainder (X B:Ω→Vec p)(i j k:Fin p)(w:Ω):ℝ:=
    B w i*B w j*B w k-X w i*X w j*X w k

theorem affine_moment_transfer (μ:Measure Ω)[IsProbabilityMeasure μ](r:Ω→ℝ)
    (X B Q:Ω→Vec p)(mr:Measurable r)(mx:Measurable X)(mb:Measurable B)(mq:Measurable Q)
    {h J K U:ℝ}(hp:0<h)(jp:0≤J)(kp:0<K)(rn:∀w,1≤r w)
    (hcap:∀w,h*r w≤U)(xr:∀w j,|X w j|≤r w)(e2:(∫w,r w^2 ∂μ)≤K)
    (d:∀w j,|B w j-X w j|≤J*h*r w^2)
    (rem:∀w j,|B w j-X w j+h*Q w j|≤J*h^2*(r w^3+(∫z,r z^3 ∂μ)*r w^2)):
    (∀i j,|∫w,covRemainder X B Q h i j w ∂μ|≤(J^2+2*J*(1+K))*h^2*(∫z,r z^4 ∂μ)) ∧
    (∀i j k,h*|∫w,cubicRemainder X B i j k w ∂μ|≤3*J*(1+J*U)^2*h^2*(∫z,r z^4 ∂μ)):=by
  let s:=∫w,r w^3 ∂μ
  have rp(w):0≤r w:=(show (0:ℝ)≤1 by norm_num).trans (rn w)
  have up:0≤U:=(integral_nonneg (μ:=μ) (fun w=>mul_nonneg hp.le (rp w))).trans (by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using integral_mono_of_nonneg (μ:=μ) (ae_of_all _ (fun w=>mul_nonneg hp.le (rp w))) (integrable_const U) (ae_of_all _ hcap))
  have ir(j:ℕ):Integrable (fun w=>r w^j) μ:=by
    apply (integrable_const (μ:=μ) ((U/h)^j)).mono' (mr.pow_const j).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rp w) _)];exact pow_le_pow_left₀ (rp w) ((le_div_iff₀ hp).2 (by simpa [mul_comm] using hcap w)) _)
  have sp:0≤s:=integral_nonneg (fun w=>pow_nonneg (rp w) _)
  have cs:s^2≤K*(∫w,r w^4 ∂μ):=radial_cauchy μ r kp ir e2
  let dom:=fun w=>J^2*h^2*r w^4+2*J*h^2*(r w^4+s*r w^3)
  have idm:Integrable dom μ:=((ir 4).const_mul _).add (((ir 4).add ((ir 3).const_mul _)).const_mul _)
  constructor
  · intro i j
    let D:=fun w j=> B w j-X w j
    let V:=fun w j=> D w j+h*Q w j
    have id(w):covRemainder X B Q h i j w=D w i*D w j+X w i*V w j+V w i*X w j:=by dsimp [covRemainder,D,V];ring
    have bd(w):|covRemainder X B Q h i j w|≤dom w:=by
      have dd:=mul_le_mul (d w i) (d w j) (abs_nonneg _) (by positivity)
      have ar:=mul_le_mul (xr w i) (rem w j) (abs_nonneg _) (rp w)
      have s0:0≤(∫z,r z^3 ∂μ):=sp
      have w0:=rp w
      have ra:=mul_le_mul (rem w i) (xr w j) (abs_nonneg _) (by positivity)
      rw [id];apply (abs_add ..).trans ((add_le_add_right (abs_add ..) _).trans ?_)
      simp only [abs_mul];dsimp only [D,V,dom,s];linarith only [dd,ar,ra]
    have im:Integrable (fun w=>covRemainder X B Q h i j w) μ:=idm.mono'
      (show Measurable (fun w=>covRemainder X B Q h i j w) from by unfold covRemainder;fun_prop).aestronglyMeasurable
      (ae_of_all _ bd)
    apply (abs_integral_le_integral_abs ..).trans ((integral_mono im.abs idm bd).trans ?_)
    dsimp only [dom];rw [integral_add (f:=fun w=>J^2*h^2*r w^4) (g:=fun w=>2*J*h^2*(r w^4+s*r w^3)) ((ir 4).const_mul _) (((ir 4).add ((ir 3).const_mul _)).const_mul _),integral_const_mul,integral_const_mul,integral_add (ir 4) ((ir 3).const_mul _),integral_const_mul]
    change _+2*J*h^2*((∫z,r z^4 ∂μ)+s*s)≤_
    nlinarith only [mul_le_mul_of_nonneg_left cs (show 0≤2*J*h^2 by positivity)]
  · intro i j k
    let W:=1+J*U
    have w1:1≤W:=by dsimp [W];linarith only [mul_nonneg jp up]
    have wp:0≤W:=zero_le_one.trans w1
    have bx(w)(j):|B w j|≤W*r w:=by
      apply (show |B w j|≤|B w j-X w j|+|X w j| from by simpa only [sub_zero] using abs_sub_le (B w j) (X w j) 0).trans
      dsimp [W];nlinarith only [d w j,xr w j,mul_le_mul_of_nonneg_right (hcap w) (mul_nonneg jp (rp w))]
    have xx(w)(j):|X w j|≤W*r w:=(xr w j).trans (le_mul_of_one_le_left (rp w) w1)
    let g:=fun w=>3*J*W^2*h*r w^4
    have gm:Integrable g μ:=(ir 4).const_mul _
    have bd(w):|cubicRemainder X B i j k w|≤g w:=by
      have ia:cubicRemainder X B i j k w=(B w i-X w i)*B w j*B w k+
        X w i*(B w j-X w j)*B w k+X w i*X w j*(B w k-X w k):=by dsimp only [cubicRemainder];ring
      rw [ia];apply (abs_add ..).trans ((add_le_add_right (abs_add ..) _).trans ?_)
      simp only [abs_mul]
      have one(a c t:ℝ)(an:0≤a)(cn:0≤c)(tn:0≤t)(al:a≤J*h*r w^2)(cl:c≤W*r w)(tl:t≤W*r w):
          a*c*t≤J*W^2*h*r w^4:=by
        have w0:=rp w
        apply (mul_le_mul (mul_le_mul al cl cn (by positivity)) tl tn (by positivity)).trans_eq;ring
      have t1:=one _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (d w i) (bx w j) (bx w k)
      have t2:=one _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (d w j) (xx w i) (bx w k)
      have t3:=one _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (d w k) (xx w i) (xx w j)
      dsimp only [g];linarith only [t1,t2,t3]
    have im:Integrable (fun w=>cubicRemainder X B i j k w) μ:=gm.mono'
      (show Measurable (fun w=>cubicRemainder X B i j k w) from by unfold cubicRemainder;fun_prop).aestronglyMeasurable
      (ae_of_all _ bd)
    apply (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs ..).trans (integral_mono im.abs gm bd)) hp.le).trans_eq
    dsimp only [g,W];rw [integral_const_mul];ring
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.affine_moment_transfer
