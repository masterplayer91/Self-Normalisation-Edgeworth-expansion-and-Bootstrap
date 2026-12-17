import FixedDamping
import FixedInversion

noncomputable section
namespace SelfNormalized.FixedDimension
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments CutProjection ProjectionDisk ShiftedInversion
open scoped BigOperators Topology

def polyCost (m:ℕ)(c:ℝ):ℝ:=(c/2)⁻¹^m*(m.factorial:ℝ)*exp c

theorem poly_gaussian {c v:ℝ} (cp:0<c) (vp:0≤v) (m:ℕ) :
    (2+v)^m*exp (-c*v)≤polyCost m c*exp (-(c/2)*v) := by
  have p0:0≤(c/2)*(2+v):=by positivity
  have pa:= (div_le_iff₀ (by positivity : 0<(m.factorial:ℝ))).mp (pow_div_factorial_le_exp _ p0 m)
  rw [mul_pow] at pa
  have t:=mul_le_mul_of_nonneg_left pa (show 0≤(c/2)⁻¹^m by positivity)
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ (by positivity : c/2≠0),one_pow,one_mul] at t
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_eq
  unfold polyCost
  calc _=((c/2)⁻¹^m*(m.factorial:ℝ))*(exp ((c/2)*(2+v))*exp (-c*v)):=by ring
       _=_:=by rw [←exp_add,show c/2*(2+v)+-c*v=c+(-(c/2)*v) by ring,exp_add];ring

theorem band_penalty {c a E:ℝ} (cp:0<c)(ap:0<a):
    ∀ᶠ x:ℝ in atTop,x^E*exp (-c*x^a)≤x⁻¹ := by
  have lim: Tendsto (fun x:ℝ=>(x^a)^((E+1)/a)*exp (-c*(x^a))) atTop (𝓝 0):=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((E+1)/a) c cp).comp (tendsto_rpow_atTop ap)
  filter_upwards [lim.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with x b xp
  rw [←rpow_mul xp.le,show a*((E+1)/a)=E+1 by field_simp [ap.ne'],rpow_add xp,rpow_one] at b
  apply (mul_le_mul_iff_of_pos_right xp).mp;rw [inv_mul_cancel₀ xp.ne']
  linarith only [show x^E*exp (-c*x^a)*x=x^E*x*exp (-c*x^a) by ring,b.le]

/-- Low-frequency Gaussian damping pays the exact Jacobian of convolution. The complementary
Cramér plateau is negligible for every fixed k under polynomial bandwidth n^-10. -/
theorem fixed_frequency_integration (k:ℕ) {κ c:ℝ}(kp:0<κ)(cp:0<c):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β H A B U:ℝ}, n⁻¹≤β→1≤H→0≤A→0≤B→0≤U→
    ∀(F R:V k→ℂ),
     (∀ξ, 1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)→‖F ξ-R ξ‖≤U*β*H^8*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     (∀ξ, ‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
     (∀ξ, ‖R ξ‖≤B*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     let σ:=n^(-10:ℝ)
     (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*(U+A+B)*β*H^8 :=by
  let d:=min c (κ/2)/4
  have dp:0<d:=by dsimp [d];positivity
  let G:=polyCost 8 κ
  have gp:0≤G:=by dsimp [G,polyCost];positivity
  let Vc:=(sqrt (2*π))⁻¹^2*sqrt (π/(κ/2))
  have vp:0≤Vc:=by dsimp [Vc];positivity
  let Y:=(sqrt (2*π))⁻¹^k
  have yp:0≤Y:=by dsimp [Y];positivity
  let C:=1+G*Vc^k+Y*(1+G)
  have cp':0<C:=by dsimp [C];positivity
  refine ⟨C,cp',?_⟩
  filter_upwards [band_penalty (E:=10*k) dp (by norm_num : (0:ℝ)<1/32),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).eventually_ge_atTop 2] with n decay n1 rad
  intro β H A B U bdu H1 an bn un F R low far ref σ
  have np:0<n:=by linarith
  have sp:0<σ:=rpow_pos_of_pos np _
  have βp:0≤β:=(inv_nonneg.mpr np.le).trans bdu
  let E:=fun z:V k=>energy σ z
  have en(z:V k):0≤E z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have esc (z:V k): (∑j,((σ⁻¹ • z) j)^2)=E z:=by simp [E,energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have sqrtB {x:ℝ} (xn:0≤x):1+sqrt x≤2+x:=by nlinarith [sq_nonneg (sqrt x-1),sq_sqrt xn]
  have pbd (z:V k):(1+sqrt (E z))^8*exp (-κ*E z)≤G*exp (-(κ/2)*E z):=by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (sqrtB (en z)) _) (exp_pos _).le).trans (poly_gaussian kp (en z) 8)
  let N:=n^(1/32:ℝ)
  have Nn: N≤n:=by dsimp [N];simpa only [rpow_one] using rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/32:ℝ)≤1)
  have N0:0≤N:=by dsimp [N];positivity
  have strong(z:V k)(out:¬1+sqrt (E z)≤n^(1/64:ℝ)):N/4≤E z:=by
    have x:n^(1/64:ℝ)/2≤sqrt (E z):=by linarith
    have sq:=pow_le_pow_left₀ (by positivity) x 2
    rw [div_pow,←rpow_mul_natCast np.le,show (1/64:ℝ)*(2:ℕ)=1/32 by norm_num,sq_sqrt (en z)] at sq
    exact_mod_cast sq
  let floor:=(A+B*G)*exp (-d*N)
  have floor0:0≤floor:=by dsimp [floor];positivity
  let coeff:=U*β*H^8*G
  have coeffp:0≤coeff:=by dsimp [coeff];positivity
  have point(z:V k): ‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖≤coeff*exp (-(κ/2)*E z)+floor:=by
    by_cases central:1+sqrt (E z)≤n^(1/64:ℝ)
    · obtain ll:=low (σ⁻¹ • z) (esc z ▸ central)
      rw [esc z,mul_assoc (U*β*H^8)] at ll
      apply ll.trans;apply le_add_of_le_of_nonneg _ floor0
      simpa only [coeff,mul_assoc] using mul_le_mul_of_nonneg_left (pbd z) (show 0≤U*β*H^8 by positivity)
    · have out:=strong z central
      have mn:N/4≤min (E z) n:=le_min out (by linarith)
      have hc:d*N≤c*(min (E z) n):=by
        have mul:=mul_le_mul_of_nonneg_left mn cp.le
        dsimp [d];nlinarith only [mul,mul_le_mul_of_nonneg_right (min_le_left c (κ/2)) N0]
      have hk:d*N≤(κ/2)*E z:=by
        have mul:=mul_le_mul_of_nonneg_left out (by linarith : 0≤κ/2)
        dsimp [d];nlinarith only [mul,mul_le_mul_of_nonneg_right (min_le_right c (κ/2)) N0]
      have fa:=far (σ⁻¹ • z);have re:=ref (σ⁻¹ • z)
      rw [esc z] at fa re;rw [mul_assoc] at re
      have fa':=fa.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -c*min (E z) n≤ -d*N by linarith)) an)
      have re' := re.trans (mul_le_mul_of_nonneg_left ((pbd z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(κ/2)*E z≤ -d*N by linarith)) gp)) bn)
      apply (norm_sub_le ..).trans (le_add_of_nonneg_of_le (mul_nonneg coeffp (exp_pos _).le) _)
      dsimp [floor];linarith only [fa',re',show (A+B*G)*exp (-d*N)=A*exp (-d*N)+B*(G*exp (-d*N)) by ring]
  have im : Integrable (fun z:V k=>exp (-(κ/2)*E z)) (freq k):=by
    apply (integrable_const (μ:=freq k) (1:ℝ)).mono' _ (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg kp.le (en z)]))
    apply Measurable.aestronglyMeasurable;unfold E energy;fun_prop
  have ib:=integral_mono_of_nonneg (μ:=freq k) (ae_of_all _ fun _=>norm_nonneg _) ((im.const_mul coeff).add (integrable_const floor)) (ae_of_all _ point)
  simp only [Pi.add_apply] at ib
  rw [integral_add (im.const_mul coeff) (integrable_const floor),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at ib
  let X:=(sqrt (2*π)*σ)⁻¹^k
  have Xp:0≤X:=by dsimp [X];positivity
  have factor:X*(((sqrt (2*π))⁻¹*(σ*sqrt (π/(κ/2))))^k)=Vc^k:=by
    dsimp [X,Vc];rw [←mul_pow];congr 1;field_simp;ring
  have xeq:X=Y*n^(10*(k:ℝ)):=by
    dsimp [X,Y,σ];rw [mul_inv, mul_pow,←rpow_neg np.le,neg_neg,←rpow_mul_natCast np.le]
  have vbd:=gaussian_frequency_volume (show 0<κ/2 by linarith) sp k
  have mb:=mul_le_mul_of_nonneg_left (ib.trans (add_le_add_right (mul_le_mul_of_nonneg_left vbd coeffp) _)) Xp
  have fl:X*floor≤Y*(A+B*G)*β:=by
    rw [xeq];dsimp [floor,N] at *
    calc _=(Y*(A+B*G))*(n^(10*(k:ℝ))*exp (-d*n^(1/32:ℝ))):=by ring
         _≤_:=mul_le_mul_of_nonneg_left (decay.trans bdu) (by positivity)
  have h8:1≤H^8:=one_le_pow₀ H1
  have main: X*(coeff*((sqrt (2*π))⁻¹*(σ*sqrt (π/(κ/2))))^k)=coeff*Vc^k:=by rw [←factor];ring
  change X*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k)≤_
  apply mb.trans
  rw [mul_add,main]
  have inc:=mul_le_mul_of_nonneg_left h8 (show 0≤Y*(A+B*G)*β by positivity)
  let T:=(U+A+B)*β*H^8
  have Tn:0≤T:=by dsimp [T];positivity
  have ub: U*β*H^8≤T:=by dsimp [T];gcongr <;> linarith
  have za:A+B*G≤(1+G)*(U+A+B):=by nlinarith only [un,bn,mul_nonneg gp (add_nonneg un an)]
  have term1:coeff*Vc^k≤G*Vc^k*T:=by
    calc _=(G*Vc^k)*(U*β*H^8):=by dsimp [coeff];ring
         _≤_:=mul_le_mul_of_nonneg_left ub (by positivity)
  have term2:X*floor≤Y*(1+G)*T:=by
    apply fl.trans;apply (le_mul_of_one_le_right (show 0≤Y*(A+B*G)*β by positivity) h8).trans
    calc _ ≤Y*((1+G)*(U+A+B))*β*H^8:=by gcongr
         _ = _ :=by dsimp [T];ring
  apply (add_le_add term1 term2).trans
  rw [show C*(U+A+B)*β*H^8=C*T by dsimp [T];ring]
  rw [←add_mul];apply mul_le_mul_of_nonneg_right _ Tn;dsimp [C];linarith

end SelfNormalized.FixedDimension
