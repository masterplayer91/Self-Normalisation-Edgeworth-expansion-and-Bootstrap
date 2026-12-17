import ScalarBandwidthCore
noncomputable section
namespace SelfNormalized.ScalarTangent
open Real Deletion AdaptiveMarks
open scoped BigOperators

/-- Uniform unsmoothing for the signed scalar tangent, with explicit bandwidth
and one common constant for all n, x, gamma and clipping thresholds. -/
theorem bandwidth_relative {b c K H0:ℝ}(bp:0<b)(cp:0<c)(kp:0<K)(Hn:0≤H0):
    ∃C τ0:ℝ,0<C ∧ 1≤τ0 ∧ ∀{n:ℕ}{τ r h x E H F u β T:ℝ},0<n → τ0≤τ → 0<r →
    (n:ℝ)*r^2=1 → r*h*τ=1 → 1≤h → 0≤x → x≤h → 0≤E → E≤K*(F+u^2) → 0≤H → H≤H0 →
    1/(n:ℝ)≤F  →  |β| *h^3≤1 → exp (-(c/2)*T^2)≤K*F →
    let a:=max 1 x
    let N:=b^2/r^2
    let σ:=bandwidth (bandK c b) n
    let δ:=bandShift (bandK c b) n
    let R:=exp (a^2/2)
    let I:=(R*amplitude*E+R*H*exp (-(c/2)*T^2))*((sqrt (2*π))⁻¹^2*sqrt (π/(c/2)))+
       (sqrt (2*π)*σ)⁻¹*(R*H)*exp (-c*N)
    I*exp (σ^2*a^2/2-a*x+a*δ)/a+σ^2/δ^2+
      sqrt (3*(1+β^2/6+β^2*x^2/2))*(sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ)))+σ^2/δ^2)≤
        C*gaussianTail x*(F+u^2):=by
  obtain ⟨M,mp,mills⟩:=mills_all
  let g:=bandK c b
  have gp:0<g:=by unfold g bandK;positivity
  let φ:=(sqrt (2*π))⁻¹
  let S:=(sqrt (2*π))⁻¹^2*sqrt (π/(c/2))
  let U:=2/(g/2)^2
  let B:=(amplitude*K+H0*K)*S+φ*H0*(2/(7*g)^2)
  let Rg:=exp (U^2/2+U)
  let V:=M*(2/(g/8)^2)
  let W:=sqrt (4*φ)
  let D:=B*Rg*M+(1+3*(W+1))*V
  have φ0:0≤φ:=by dsimp [φ];positivity
  have S0:0≤S:=by dsimp [S];positivity
  have amp:0≤amplitude:=by norm_num [amplitude]
  have B0:0≤B:=by dsimp [B];positivity
  have Vp:0<V:=by dsimp [V];positivity
  have W0:0≤W:=sqrt_nonneg _
  have Rgp:0<Rg:=exp_pos _
  have Dp:0<D:=by dsimp [D];positivity
  refine ⟨D,bandStart g,Dp,le_max_left ..,?_⟩
  intro n τ r h x E H F u β T hn t0 rp nr ht h1 x0 xh E0 ebd hh hbd fl sk mid a N σ δ R I
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have np:0<(n:ℝ):=by exact_mod_cast hn
  obtain ⟨ap,ah,an,x2⟩:=bandwidthGeometry n1 rp h1 gp t0 x0 xh nr ht
  have ma:exp (a^2/2-a*x)≤M*a*gaussianTail x:=mills x x0
  have floor0:=bandFloor n1 gp an x2 fl ma mp.le
  have Q0:0≤gaussianTail x:=ENNReal.toReal_nonneg
  have Fp:0≤F:=(by positivity : (0:ℝ)≤1/(n:ℝ)).trans fl
  let ε:=F+u^2
  have Fε:F≤ε:=le_add_of_nonneg_right (sq_nonneg _)
  have ep:0≤ε:=Fp.trans Fε
  have rn:0<R:=exp_pos _
  have sn:0<σ:=exp_pos _
  obtain ⟨pert,noise,δsize⟩:=bandFactors n1 ap.le an gp
  have NU:N=b^2*(n:ℝ):=by dsimp only [N];field_simp;linear_combination -(b^2)*nr
  have dec: σ⁻¹*exp (-c*N)=exp (-((n:ℝ)*(7*g))):=by
    dsimp only [σ,bandwidth];rw [←Real.exp_neg,←exp_add,NU];dsimp only [g,bandK];congr 1;ring
  have tail:σ⁻¹*exp (-c*N)≤(2/(7*g)^2)*ε:=by
    rw [dec]
    have fb:=floor_budget (m:=(n:ℝ)) (g:=7*g) (a:=1) np (by positivity) n1 fl
    simpa only [one_mul] using fb.trans (mul_le_mul_of_nonneg_left Fε (by positivity))
  have mid':exp (-(c/2)*T^2)≤K*ε:=mid.trans (mul_le_mul_of_nonneg_left Fε kp.le)
  have IH:I≤R*B*ε:=by
    dsimp only [I]
    have c1:=mul_le_mul_of_nonneg_left ebd (mul_nonneg rn.le amp)
    have c2:=mul_le_mul (mul_le_mul_of_nonneg_left hbd rn.le) mid' (exp_pos _).le (mul_nonneg rn.le Hn)
    have low: (R*amplitude*E+R*H*exp (-(c/2)*T^2))*S≤(R*amplitude*(K*ε)+(R*H0)*(K*ε))*S:=
      mul_le_mul_of_nonneg_right (add_le_add c1 c2) S0
    have hi:(sqrt (2*π)*σ)⁻¹*(R*H)*exp (-c*N)≤(φ*(R*H0))*((2/(7*g)^2)*ε):=by
      rw [mul_inv_rev,show σ⁻¹*(√(2*π))⁻¹*(R*H)*exp (-c*N)=φ*(R*H)*(σ⁻¹*exp (-c*N)) by dsimp [φ];ring]
      apply mul_le_mul _ tail (by positivity) (by positivity)
      gcongr
    exact (add_le_add low hi).trans_eq (by dsimp only [B];ring)
  have weighted:R*exp (σ^2*a^2/2-a*x+a*δ)≤M*a*gaussianTail x*Rg:=by
    have P:exp (σ^2*a^2/2+a*δ)≤Rg:=exp_le_exp.mpr pert
    have prod:=mul_le_mul ma P (exp_pos _).le (mul_nonneg (mul_nonneg mp.le ap.le) Q0)
    calc _=exp (a^2/2-a*x)*exp (σ^2*a^2/2+a*δ):=by dsimp only [R];rw [←exp_add,←exp_add];congr 1;ring
         _≤_:=prod
  have coeff:I*exp (σ^2*a^2/2-a*x+a*δ)/a≤B*Rg*M*gaussianTail x*ε:=by
    apply (div_le_iff₀ ap).2
    calc _≤(R*B*ε)*exp (σ^2*a^2/2-a*x+a*δ):=mul_le_mul_of_nonneg_right IH (exp_pos _).le
         _=(B*ε)*(R*exp (σ^2*a^2/2-a*x+a*δ)):=by ring
         _≤(B*ε)*(M*a*gaussianTail x*Rg):=mul_le_mul_of_nonneg_left weighted (mul_nonneg B0 ep)
         _=_:=by ring
  have cutoff:exp (-(g*(n:ℝ))/4)≤V*gaussianTail x*ε:=
    floor0.trans (mul_le_mul_of_nonneg_left Fε (mul_nonneg Vp.le Q0))
  have nr':σ^2/δ^2≤V*gaussianTail x*ε:=noise.trans cutoff
  have δb:sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ))) ≤W*(V*gaussianTail x*ε):=
    δsize.trans (mul_le_mul_of_nonneg_left cutoff W0)
  have sn':0≤sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ)))+σ^2/δ^2:=by positivity
  have hsign:=mul_le_mul (bandMagnitude h1 x0 xh sk) (add_le_add δb nr') sn' (by norm_num : (0:ℝ)≤3)
  exact (add_le_add (add_le_add coeff nr') hsign).trans_eq (by dsimp only [D,ε];ring)

end SelfNormalized.ScalarTangent
