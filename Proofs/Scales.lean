import TestedTerms
import ZeroTotal
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments CutProjection Filter Real
open scoped Topology BigOperators

def physicalCap (L D:ℝ):ℕ:=⌈L*D/log D⌉₊

/-- Any fixed positive leading constant in the growing order D/log(D)
is compatible with the derivative geometric ratio and the finite-order cap. -/
theorem capEventually {L C:ℝ} (l0:0<L) (c1:1≤C) (K:ℕ):
    ∀ᶠ D:ℝ in atTop, K≤physicalCap L D ∧ C*physicalCap L D/D≤1/2 ∧ (physicalCap L D:ℝ)≤D:=by
  have lim:Tendsto (fun D:ℝ=>log D/D) atTop (𝓝 0):=by simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have k0:0≤(K:ℝ):=Nat.cast_nonneg _
  have lc:0<L/((K:ℝ)+1):=by positivity
  filter_upwards [lim.eventually_lt_const lc,tendsto_log_atTop.eventually_ge_atTop (4*C*L+1),
    eventually_ge_atTop (4*C+1)] with D small huge lg
  have c0:0<C:=by linarith
  have d0:0<D:=by linarith
  have g0:0<log D:=by nlinarith [mul_pos c0 l0]
  have T:0≤L*D/log D:=by positivity
  have cap:((physicalCap L D):ℝ)≤L*D/log D+1:=(Nat.ceil_lt_add_one T).le
  have kR:(K:ℝ)≤L*D/log D:=by
    apply (le_div_iff₀ g0).mpr
    have b:log D*((K:ℝ)+1)<L*D:= (div_lt_div_iff₀ d0 (by positivity)).mp small
    linarith
  have a1:C*(L*D/log D)≤D/4:=by
    rw [←mul_div_assoc];apply (div_le_iff₀ g0).mpr
    nlinarith [mul_le_mul_of_nonneg_right huge d0.le]
  have a2:C*(physicalCap L D)≤D/2:=by
    have b:=mul_le_mul_of_nonneg_left cap c0.le
    rw [mul_add,mul_one] at b;linarith
  have c2: 0≤(physicalCap L D:ℝ):=by positivity
  refine ⟨Nat.cast_le.mp (kR.trans (Nat.le_ceil _)),(div_le_iff₀ d0).mpr (by linarith),?_⟩
  nlinarith [mul_le_mul_of_nonneg_right c1 c2]

theorem exactScales (n p:ℕ) (hn:0<n) (hp:0<p) {q D:ℝ} (dp:0<D):
    let τ:=(D*paperX n p)⁻¹
    let h:=(√n)⁻¹
    let x:=√(ell p)
    τ*(h*x)=D⁻¹ ∧ (n:ℝ)*τ^(-q)=tailScale n p q*D^q ∧ h*x^3=wScale n p:=by
  intro τ h x
  have n0:0<(n:ℝ):=by exact_mod_cast hn
  have p1:1≤(p:ℝ):=by exact_mod_cast hp
  have el:0<ell p:=by dsimp [ell];linarith [log_nonneg p1]
  have h0:0<√(n:ℝ):=sqrt_pos_of_pos n0
  have x0:0<paperX n p:=by dsimp [paperX];positivity
  have e:h*x=paperX n p:=by dsimp [h,x,paperX];ring
  constructor
  · rw [e];dsimp [τ];field_simp;ring
  constructor
  · dsimp [τ];rw [inv_rpow (mul_nonneg dp.le x0.le),rpow_neg (mul_nonneg dp.le x0.le),inv_inv,
      mul_rpow dp.le x0.le,←population_tail_identity hn hp q];ring
  · rw [←population_cubic_identity hn hp,←e,mul_pow]
    have hh:n*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt n0.le,mul_inv_cancel₀ n0.ne']
    calc h*x^3=(n*h^2)*h*x^3:=by rw [hh,one_mul]
         _=_:=by ring

theorem tailCutEventually {q:ℝ} (q0:0<q):
    ∀ᶠ D:ℝ in atTop,∀(n p:ℕ),0<n→0<p→tailScale n p q≤exp (1-D)→
      1≤(D*paperX n p)⁻¹ ∧ n*((D*paperX n p)⁻¹)^(-q)≤1:=by
  have lim:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 zero_lt_one
  have little:=lim.eventually_lt_const (exp_pos (-1))
  filter_upwards [manuscript_cutoff_growth q0,little,eventually_ge_atTop (1:ℝ)] with D cut little D1
  intro n p hn hp bound
  have p1:1≤(p:ℝ):=by exact_mod_cast hp
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have d0:0<D:=by linarith
  have L0:0<ell p:=by dsimp [ell];linarith [log_nonneg p1]
  have x0:0<paperX n p:=by dsimp [paperX];positivity
  have a:=cut n (paperX n p) n1 x0 (by rwa [population_tail_identity hn hp q])
  refine ⟨(one_le_exp (by positivity)).trans a,?_⟩
  rw [(exactScales n p hn hp d0 (q:=q)).2.1]
  apply (mul_le_mul_of_nonneg_right bound (rpow_nonneg d0.le q)).trans
  have b:=mul_le_mul_of_nonneg_left little.le (exp_pos 1).le
  rw [←exp_add,add_neg_cancel,exp_zero] at b
  rw [sub_eq_add_neg,exp_add]
  convert b using 1;simp;ring

theorem cubicCutEventually {s:ℕ} (ss:1≤s) {C:ℝ} (c1:1≤C):
    ∀ᶠ D:ℝ in atTop,∀(n p m:ℕ),0<n→0<p→(m:ℝ)≤D→(wScale n p)^s≤exp (1-D)→
      (n:ℝ)≤((D*paperX n p)⁻¹)^3 ∧ exp 3*((6*C)*m)^3*wScale n p≤1/2:=by
  have sp:0<(s:ℝ):=by exact_mod_cast ss
  let A:=max 1 (2*exp 3*(6*C)^3)
  have ap:0<A:=(zero_lt_one.trans_le (le_max_left _ _))
  have bound0:0<((exp ((1:ℝ)/s))*A)⁻¹:=by positivity
  have lim:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1/(s:ℝ)) (by positivity)
  filter_upwards [lim.eventually_lt_const bound0,eventually_ge_atTop (1:ℝ)] with D sm D1
  intro n p m hn hp mm ww
  have d0:0<D:=by linarith
  have p1:1≤(p:ℝ):=by exact_mod_cast hp
  have el:0<ell p:=by dsimp [ell];linarith [log_nonneg p1]
  have xx:0<paperX n p:=by dsimp [paperX];positivity
  have wp:0≤wScale n p:=by rw [←population_cubic_identity hn hp];positivity
  have wb:wScale n p≤exp ((1-D)/s):=by
    apply (pow_le_pow_iff_left₀ wp (exp_pos _).le (by omega : s≠0)).mp
    rw [←exp_nat_mul]
    convert ww using 2;field_simp
  have decay:D^3*wScale n p≤A⁻¹:=by
    apply (mul_le_mul_of_nonneg_left wb (by positivity : 0≤D^3)).trans
    have e:(1-D)/(s:ℝ)=1/s+(-(1/s)*D):=by ring
    rw [e,exp_add]
    rw [inv_eq_one_div];apply (le_div_iff₀ ap).mpr
    have aux:=sm.le
    rw [inv_eq_one_div,le_div_iff₀ (mul_pos (exp_pos _) ap)] at aux
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] at aux
    convert aux using 1;ring
  have n0:0<n*(paperX n p)^3:=by positivity
  have unit:A⁻¹≤1:=inv_le_one_of_one_le₀ (le_max_left _ _)
  constructor
  · rw [inv_pow,inv_eq_one_div]
    apply (le_div_iff₀ (pow_pos (mul_pos d0 xx) _)).mpr
    have e:=decay.trans unit
    rw [←population_cubic_identity hn hp] at e
    rw [mul_pow];nlinarith
  · have c0:0≤C:=by linarith
    have base:2*exp 3*(6*C)^3≤A:=le_max_right _ _
    have r:=mul_le_mul_of_nonneg_right base (mul_nonneg (pow_nonneg d0.le 3) wp)
    have budget:=mul_le_mul_of_nonneg_left decay ap.le
    rw [mul_inv_cancel₀ ap.ne'] at budget
    have nm:=pow_le_pow_left₀ (Nat.cast_nonneg m) mm 3
    have pur:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nm (by positivity : 0≤exp 3*(6*C)^3)) wp
    rw [mul_pow];nlinarith


/-- The polynomial comparison in manuscript scales, with all growing order
and cutoff requirements verified, uniformly in both sample size and dimension. -/
theorem paperPolynomialComparison (s:ℕ) (ss:2≤s) {q M H B₁:ℝ} (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ))
    (hM:0≤M) (hb:0<B₁) (hH:1≤H) :
    ∃ K:ℝ,0<K ∧ ∀ᶠ D:ℝ in atTop,∀{n p:ℕ},0<n→0<p→
    tailScale n p q≤exp (1-D)→(wScale n p)^s≤exp (1-D)→
    ∀(P:RowLaw p) (A:Fin p→Fin p→ℝ) (R:Set (Vec p)) (G:ℝ),0≤G→standardRows P→momentBound P q M→
    mixedGaussianBound A R H (√(ell p)) G (physicalCap B₁ D)→
    |testedQm P (D*paperX n p)⁻¹ n (physicalCap B₁ D) A R-expansion P A R s n|≤
      K*G*(tailScale n p q*D^q+(wScale n p)^s):=by
  let C:=32*exp 1*H*(32*(1+M))
  have C1:1≤C:=by
    have e:=one_le_exp (show (0:ℝ)≤1 by norm_num)
    have a:=mul_le_mul e hH (by linarith) (by positivity)
    have b:=mul_le_mul a (show 1≤1+M by linarith) (by linarith) (by positivity)
    dsimp [C];nlinarith
  let K:=2+2*(6*C*s)^(3*s)
  have B0:0≤(6*C*s)^(3*s):=by positivity
  have q0:0<q:=(show (0:ℝ)<(s+1:ℕ) by positivity).trans_le lo
  refine ⟨K,by dsimp [K];positivity,?_⟩
  filter_upwards [capEventually hb C1 (3*(s-1)),tailCutEventually q0,cubicCutEventually (by omega : 1≤s) C1,
    eventually_ge_atTop (1:ℝ)] with D mBound tBound cBound D1
  intro n p hn hp tail skew P A R G G0 std mom jac
  let m:=physicalCap B₁ D
  let τ:=(D*paperX n p)⁻¹
  let x:=√(ell p)
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  have x1:1≤x:=by rw [←sqrt_one];exact sqrt_le_sqrt el
  have t:=tBound n p hn hp tail
  have c:=cBound n p m hn hp mBound.2.2 skew
  have ex:=exactScales n p hn hp (q:=q) (by linarith : 0<D)
  obtain ⟨eu,ev,ew⟩:=ex
  have size:C*m*(τ*((√n)⁻¹*x))≤1/2:=by rw [eu,←div_eq_mul_inv];exact mBound.2.1
  have rate:exp 3*(6*C*m)^3*((√n)⁻¹*x^3)≤1/2:=by rw [ew];exact c.2
  have b:=rectanglePolynomialComparison P std A R s n m lo hi t.1 hM x1 hH G0 mom (by omega) mBound.1 hn c.1 t.2 jac size rate
  rw [ev,ew] at b
  apply b.trans
  have tail0:0≤tailScale n p q*D^q:=by
    dsimp [tailScale];positivity
  have w0:0≤(wScale n p)^s:=by dsimp [wScale];positivity
  dsimp only [K]
  change G*(2*(tailScale n p q*D^q)+2*((6*C*s)^(3*s)*(wScale n p)^s))≤_
  nlinarith [mul_nonneg (mul_nonneg G0 B0) tail0,mul_nonneg G0 w0]

/-- The same actual polynomial in the zero joint skewness range with
only the fractional-moment control. Uniformly no cubic-scale condition. -/
theorem paperZeroPolynomialComparison {q M H B₁:ℝ} (lo:3≤q) (hi:q≤4) (hM:0≤M) (hb:0<B₁) (hH:1≤H) :
    ∀ᶠ D:ℝ in atTop,∀{n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D)→
    ∀(P:RowLaw p) (A:Fin p→Fin p→ℝ) (R:Set (Vec p)) (G:ℝ),0≤G→standardRows P→momentBound P q M→
    (∀i j k,(∫z:Vec p,z i*z j*z k ∂(P:MeasureTheory.Measure _))=0)→
    mixedGaussianBound A R H (√(ell p)) G (physicalCap B₁ D)→
    |testedQm P (D*paperX n p)⁻¹ n (physicalCap B₁ D) A R-expansion P A R 2 n|≤
      2*G*(tailScale n p q*D^q):=by
  let C:=32*exp 1*H*(32*(1+M))
  have C1:1≤C:=by
    have e:=one_le_exp (show (0:ℝ)≤1 by norm_num)
    have a:=mul_le_mul e hH (by linarith) (by positivity)
    have b:=mul_le_mul a (show 1≤1+M by linarith) (by linarith) (by positivity)
    dsimp [C];nlinarith
  filter_upwards [capEventually hb C1 0,tailCutEventually (by linarith : 0<q),
    eventually_ge_atTop (1:ℝ)] with D mBound tBound D1
  intro n p hn hp tail P A R G G0 std mom third jac
  let m:=physicalCap B₁ D
  let τ:=(D*paperX n p)⁻¹
  let x:=√(ell p)
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  have x1:1≤x:=by rw [←sqrt_one];exact sqrt_le_sqrt el
  have t:=tBound n p hn hp tail
  obtain ⟨eu,ev,_⟩:=exactScales n p hn hp (q:=q) (by linarith : 0<D)
  have size:C*m*(τ*((√n)⁻¹*x))≤1/2:=by rw [eu,←div_eq_mul_inv];exact mBound.2.1
  have b:=zeroRectanglePolynomialComparison P std A R n m lo hi t.1 hM x1 (by linarith : 0≤H) G0 mom third t.2 jac size
  simpa only [ev] using b

end SelfNormalized.RowCoefficient
