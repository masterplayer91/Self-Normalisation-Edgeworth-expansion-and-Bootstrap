import SelfNormalized.Section821LargeMax
import SelfNormalized.Section821Small
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem central {M K η c u γ:ℝ} {Y:ℝ} (yn:0≤Y) (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ∀(f:Vec p→ℝ), Score P f Y → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Guard (k+l) Y γ u s f w₁ → Guard (k+l) Y γ u s f w₂ →
    let N:=k+l
    let H:=c*sqrt N/sqrt (logSize N p)
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)≤d →
    (3≤s → ∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    (sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x} ≤
      C*((1+sqrt (2*log p))*d+(rate N p)^2):=by
  let S:=gaussianSaddleCap η
  have Sn:0≤S:=sqrt_nonneg _
  have c4:0≤1/c^4:=by positivity
  obtain ⟨r,U,rp,Up,high⟩:=large_max yn up r0 r1 (show 0≤S*c by positivity) Mn (show 0≤S/c^3 by positivity) Kp ep
  obtain ⟨F,Fp,low⟩:=small_max yn up r0 r1 Mn Kp ep
  let ε:=min 1 (r/(1+S^3))
  have εp:0<ε:=by dsimp only [ε];positivity
  have eps:0≤1/ε^2:=by positivity
  let C:=1/ε^2+F+U*(1+3*S^3+1/c^4)+8*S+1
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data f sc gap fac s d central upper dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 N H τ W i₁ i₂ mean tilt
  let q:=1+sqrt (2*log (p:ℝ))
  let m:=sqrt (N:ℝ)
  let t:=rate N p
  let D:=logSize N p
  have d1:1≤D:=logSize_ge_one N p
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have te:t=D*sqrt D/m:=rate_sqrt_form
  have tn:0≤t:=(positive_rate N p).le
  have dp:0<D:=by linarith only [d1]
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have ts:t^2=D^3/N:=by rw [te,div_pow,mul_pow,sq_sqrt dp.le,ms];ring
  have lo:1/(N:ℝ)≤t^2:=by rw [ts];exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  have q1:1≤q:=by dsimp only [q];linarith only [sqrt_nonneg (2*log (p:ℝ))]
  have qd:0≤q*d:=mul_nonneg (zero_le_one.trans q1) dn
  have sum:0≤q*d+t^2:=add_nonneg qd (sq_nonneg _)
  by_cases small:t≤ε
  · have ru:t≤1:=small.trans (min_le_left ..)
    by_cases hs:3≤s
    · have sn:0≤s:=by linarith
      have h:=compatibility_at_hi (n:=N) P A data fac ep eu cp sn upper ru
      change 0<H ∧ s^3/m≤S^3*t ∧ (s/m)*H≤S*c ∧ s*m/H^3≤S/c^3 ∧ (N:ℝ)/H^4≤(1/c^4)*t ∧ s≤S*q ∧ q/m≤3*t at h
      obtain ⟨hp,cu,lev,bias,four,scale,risk⟩:=h
      have re:t≤r/(1+S^3):=small.trans (min_le_right ..)
      have tri:s^3/m≤r:=cu.trans (by
        have f:=(le_div_iff₀ (show 0<1+S^3 by positivity)).mp re
        nlinarith only [f,tn])
      let w:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
      have w0:0≤w:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
      have z: (sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x}≤U*(q*(d+s^3/N)+(N:ℝ)/H^4)+8*s*w:=
        high bal₁ bal₂ P A data f sc gap fac hs central tri hp lev bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 (tilt hs) i₁ i₂
      have h₁:q*(s^3/(N:ℝ))≤3*S^3*t^2:=by
        apply le_trans _ (show (3*t)*(S^3*t)=3*S^3*t^2 by ring).le
        have e:=mul_le_mul risk cu (show 0≤s^3/m by positivity) (by positivity)
        exact le_trans (by rw [←ms];exact (by ring : q*(s^3/m^2)=q/m*(s^3/m)).le) e
      have h₂:(N:ℝ)/H^4≤(1/c^4)*t^2:=by
        have id:(N:ℝ)/H^4=(1/c^4)*(D^2/N):=by
          change (N:ℝ)/(c*m/sqrt D)^4=_
          rw [div_pow,mul_pow,show (sqrt D)^4=D^2 by rw [show 4=2*2 from rfl,pow_mul,sq_sqrt dp.le],
            show m^4=(N:ℝ)^2 by rw [show 4=2*2 from rfl,pow_mul,ms]]
          field_simp;ring
        rw [id,ts]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_right₀ d1 (by decide:2≤3)) np.le) c4
      have cap:q*(d+s^3/N)+(N:ℝ)/H^4≤q*d+(3*S^3+1/c^4)*t^2:=by
        rw [mul_add,add_assoc,add_mul (3*S^3)];exact add_le_add_left (add_le_add h₁ h₂) _
      have cap':8*s*w≤8*S*(q*d):=by
        have w':=mul_le_mul scale mean w0 (mul_nonneg Sn (zero_le_one.trans q1))
        unfold w;linarith only [w']
      apply z.trans ((add_le_add (mul_le_mul_of_nonneg_left cap Up.le) cap').trans _)
      have a₀:0≤1/ε^2:=by positivity
      have bsc:U+8*S≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,mul_nonneg Up.le c4,mul_nonneg Up.le (pow_nonneg Sn 3)]
      have btr:U*(3*S^3+1/c^4)≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,Sn,Up.le]
      change _≤C*(q*d+t^2)
      convert add_le_add (mul_le_mul_of_nonneg_right bsc qd) (mul_le_mul_of_nonneg_right btr (sq_nonneg t)) using 1 <;> ring
    · have z:=low bal₁ bal₂ P A data f sc gap fac (le_of_not_ge hs) central w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 i₁ i₂
      have a:=add_le_add (mean.trans (le_mul_of_one_le_left dn q1)) lo
      have cmajor:F≤C:=by dsimp only [C];linarith only [eps,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
      exact z.trans ((mul_le_mul_of_nonneg_left a Fp.le).trans (mul_le_mul_of_nonneg_right cmajor sum))
  · have unit:(sample P N).real {x| |OrdinaryWildThreeHalves.score x+shift N f x-s|≤W x}≤1:=measureReal_le_one
    have one:1≤(1/ε^2)*t^2:=by rw [one_div,mul_comm,←div_eq_mul_inv];exact (one_le_div (sq_pos_of_pos εp)).mpr (pow_le_pow_left₀ εp.le (le_of_not_ge small) 2)
    have cmajor:1/ε^2≤C:=by dsimp only [C];linarith only [Fp.le,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
    exact unit.trans (one.trans (mul_le_mul cmajor (le_add_of_nonneg_left qd) (sq_nonneg _) Cp.le))
end OrdinaryWildThreeHalves.EvenFit.Moving
