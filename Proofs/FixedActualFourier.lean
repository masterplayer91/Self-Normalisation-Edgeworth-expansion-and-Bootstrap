import FixedPhysicalBands
import FixedTailIntegral

noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments CutProjection ProjectionDisk ShiftedInversion
open scoped BigOperators Topology

/-- The complete weighted Fourier estimate at the fixed positive tilt. Outer constants and
the index at which the estimate begins do not depend on the law or on the thresholds. -/
theorem actual_fourier {p:ℕ} (pp:0<p) {M κ K b ρ:ℝ} (m0:0≤M)(kp:0<κ)(Kp:0<K)
    (bc:0<b)(ρ0:0≤ρ)(ρ1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(t:Vec p)(q H:ℝ),
    3≤q→q≤4→momentBound P q M→standardRows P→spectralBounds P κ K→projectedGap P p b ρ→
    (∀i j,(∑k,A i k*A j k)=correl P i j)→(∀i,0≤t i ∧ t i≤H)→1≤H→H≤(n:ℝ)^(1/64:ℝ)→
    let r:=(sqrt n)⁻¹;let τ:=(r*H)⁻¹;let σ:=(n:ℝ)^(-10:ℝ)
    (sqrt (2*π)*σ)⁻¹^p*(∫z,‖tangentTransform n P τ r t (σ⁻¹ • z)-frozenTransform P r t (σ⁻¹ • z)‖ ∂freq p)≤
      C*(n:ℝ)^(1-q/2)*H^16 :=by
  let ρ':=(1+ρ)/2
  have sep:ρ<ρ':=by dsimp [ρ'];linarith
  have s1:ρ'<1:=by dsimp [ρ'];linarith
  let a:=(1-ρ'^2)/8
  have ap:0<a:=by dsimp [a];nlinarith [mul_pos (sub_pos.mpr s1) (show 0<1+ρ' by linarith)]
  let c:=a*min 1 (b^2)⁻¹
  have cp:0<c:=by dsimp [c];positivity
  let U:=exp (K*p/2)*(2*exp 1+1)*finalCost p M
  have up:0<U:=by dsimp [U, finalCost,rowPrefactor,coeffCost];positivity
  let B:=contourMoment p M K
  have bp:0<B:=by dsimp [B,contourMoment];positivity
  obtain ⟨C,Cp,integ⟩:=fixed_frequency_integration p (show 0<κ/2 by linarith) cp
  refine ⟨C*(2*U+2*B),by positivity,?_⟩
  have damp:=adaptive_damping (p:=p) (q:=3) (M:=1+M) (by norm_num) (by positivity) bc ρ0 sep s1
  rcases eventually_atTop.1 damp with ⟨T,Tbd⟩
  have tauEventually:∀ᶠ n:ℕ in atTop,T≤(n:ℝ)^(31/64:ℝ):=(tendsto_rpow_atTop (by norm_num : (0:ℝ)<31/64)|>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T
  filter_upwards [tendsto_natCast_atTop_atTop.eventually integ, fixed_central_band p pp m0 kp Kp,tauEventually,eventually_ge_atTop 1] with n intg cent t0 n1
  intro P A t q H q3 q4 mom std spec gap fac ht h1 hmax r τ σ
  have nn:1≤(n:ℝ):=by exact_mod_cast n1
  have np:0<(n:ℝ):=by linarith
  have hp:0<H:=by linarith
  have rp:0<r:=by dsimp [r];positivity
  have r1:r≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt nn)
  have sc:(n:ℝ)*r^2=1:=by dsimp [r];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have htau:r*H*τ=1:=mul_inv_cancel₀ (mul_pos rp hp).ne'
  have τlo:T≤τ:=by
    apply t0.trans;apply (le_inv_comm₀ (rpow_pos_of_pos np _) (mul_pos rp hp)).mpr
    apply (mul_le_mul_of_nonneg_left hmax rp.le).trans
    dsimp [r];rw [sqrt_eq_rpow,←rpow_neg np.le,←rpow_neg np.le,←rpow_add np];norm_num
  have β0:0≤(n:ℝ)^(1-q/2):=rpow_nonneg np.le _
  have β1:(n:ℝ)^(1-q/2)≤1:=rpow_le_one_of_one_le_of_nonpos nn (by linarith)
  have βlo:(n:ℝ)⁻¹≤(n:ℝ)^(1-q/2):=by rw [←rpow_neg_one];exact rpow_le_rpow_of_exponent_le nn (by linarith)
  have ne:(univ:Finset (Fin p)).Nonempty:=⟨⟨0,pp⟩,mem_univ _⟩
  have cen(ξ:Vec p)(Y:1+sqrt (∑i,(ξ i)^2)≤(n:ℝ)^(1/64:ℝ)):
      ‖tangentTransform n P τ r t ξ-frozenTransform P r t ξ‖≤
      U*(n:ℝ)^(1-q/2)*H^8*(1+sqrt (∑i,(ξ i)^2))^8*exp (-(κ/2)*(∑i,(ξ i)^2)):=by
    simpa only [tangentTransform,frozenTransform,U,r,τ,show ∀x:ℝ,-κ*x/2= -(κ/2)*x from fun _=>by ring] using cent P A t ξ q H q3 q4 mom std spec fac ht h1 hmax Y
  have ref(ξ:Vec p): ‖frozenTransform P r t ξ‖≤B*H^3*(1+sqrt (∑i,(ξ i)^2))^8*exp (-(κ/2)*(∑i,(ξ i)^2)) :=
    frozen_envelope pp P A t ξ q3 m0 kp Kp rp.le r1 h1 ht mom std spec fac
  have zf:=cen 0 (by simpa using (one_le_rpow nn (by norm_num : 0≤(1/64:ℝ))))
  have zr:=ref 0
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),sum_const_zero,sqrt_zero,add_zero,one_pow,mul_one,mul_zero,exp_zero] at zf zr
  have h3:H^3≤H^8:=pow_le_pow_right₀ h1 (by decide)
  have tilt:(tiltedRow P univ τ r t 1)^n≤(U+B)*H^8:=by
    rw [←tangent_zero]
    apply (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add zf zr |>.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right up.le β1) (show 0≤H^8 by positivity),
      mul_le_mul_of_nonneg_left h3 bp.le]
  have far(ξ:Vec p):‖tangentTransform n P τ r t ξ‖≤((U+B)*H^8)*exp (-c*min (∑i,ξ i^2) n):=by
    have raw:=Tbd τ τlo n P univ 1 t ξ ne (RowCoefficient.cubicMomentBound P q3 mom) gap rp h1 htau (by simp)
      (fun i _=>by rw [abs_of_nonneg (ht i).1];exact (ht i).2)
    have ue:0≤∑i,(ξ i)^2:=sum_nonneg fun i _=>sq_nonneg _
    have sd:=mul_le_mul_of_nonneg_left (damping_scale ue np bc sc) ap.le
    apply raw.trans;apply mul_le_mul tilt _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr;dsimp only [c,a] at *;nlinarith only [sd]
  have fin:=intg βlo h1 (show 0≤(U+B)*H^8 by positivity) (show 0≤B*H^3 by positivity) up.le
    (tangentTransform n P τ r t) (frozenTransform P r t) cen far ref
  apply fin.trans
  have uinc:U≤U*H^8:=le_mul_of_one_le_right up.le (one_le_pow₀ h1)
  have sum:U+(U+B)*H^8+B*H^3≤(2*U+2*B)*H^8:=by nlinarith only [uinc,mul_le_mul_of_nonneg_left h3 bp.le]
  calc C*(U+(U+B)*H^8+B*H^3)*(n:ℝ)^(1-q/2)*H^8≤C*((2*U+2*B)*H^8)*(n:ℝ)^(1-q/2)*H^8:=by gcongr
       _=_:=by ring

end SelfNormalized.FixedDimension
