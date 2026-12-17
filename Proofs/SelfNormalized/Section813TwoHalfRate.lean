/-
  §8.13.1 crossing at rate D²/n: rate form of `two_half_cramer`.
  `P(|col_j − s| ≤ W ≤ 1/s) ≤ C e^{−s²/2}(Σ_± (E_± w₁ + E_± w₂) + s³/N + ρ₀^k + ρ₀^l + N/(s h⁴))`
  with `ρ₀ = (1+ρ)/2 < 1` from the data Cramér condition (C).
-/
import SelfNormalized.Section813TwoHalf

noncomputable section

open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

theorem rowG_abs_int {p:ℕ} (P:ProbabilityMeasure (Vec p)) {M κ K h a β σ:ℝ}
    (data:dataClass P M κ K) (j:Fin p) (hh:0≤h) (an:0≤a) (bn:0≤β) (hσ:σ=1 ∨ σ=-1) :
    (∫y,|rowG a β σ h j y| ∂(P:Measure (Vec p)))≤a+2*β:=by
  have x2i:Integrable (fun y:Vec p=>(y j)^2) (P:Measure (Vec p)):=by
    apply ((data.1 j).2.2.1.add (integrable_const (1:ℝ))).mono' (((measurable_pi_apply j).pow_const 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall;intro y;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];change y j^2≤y j^4+1;nlinarith only [sq_nonneg (y j^2-1/2)]
  have gi:Integrable (fun y:Vec p=>a*((1+(y j)^2)/2)+β*((y j)^2+1)) (P:Measure (Vec p)):=
    ((((integrable_const 1).add x2i).div_const 2).const_mul a).add ((x2i.add (integrable_const 1)).const_mul β)
  have pt(y:Vec p):|rowG a β σ h j y|≤a*((1+(y j)^2)/2)+β*((y j)^2+1):=by
    have c1:|cut h (y j)|≤|y j|:=abs_cut_le h (y j)
    have c2:cut h (y j)^2≤(y j)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) c1 2
    have q:|y j|≤(1+(y j)^2)/2:=by nlinarith [sq_nonneg (|y j|-1),sq_abs (y j)]
    unfold rowG
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg an];exact mul_le_mul_of_nonneg_left (c1.trans q) an
    · have s1:|σ|=1:=by rcases hσ with h|h <;> subst h <;> norm_num
      rw [abs_mul,abs_mul,s1,one_mul,abs_of_nonneg bn]
      apply mul_le_mul_of_nonneg_left _ bn
      rw [abs_le];constructor <;> nlinarith [sq_nonneg (cut h (y j))]
  have fm:Measurable fun y=>|rowG a β σ h j y|:=(rowG_measurable a β σ h j).abs
  have fi:Integrable (fun y=>|rowG a β σ h j y|) (P:Measure (Vec p)):=
    gi.mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_abs];exact pt y)
  refine (integral_mono fi gi pt).trans (le_of_eq ?_)
  rw [integral_add (f:=fun y:Vec p=>a*((1+(y j)^2)/2)) (g:=fun y:Vec p=>β*((y j)^2+1))
      ((((integrable_const 1).add x2i).div_const 2).const_mul a) ((x2i.add (integrable_const 1)).const_mul β),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,MeasureTheory.integral_div,
    integral_add (f:=fun _=>(1:ℝ)) (g:=fun y:Vec p=>(y j)^2) (integrable_const 1) x2i,
    integral_add (f:=fun y:Vec p=>(y j)^2) (g:=fun _=>(1:ℝ)) x2i (integrable_const 1),(data.1 j).2.1]
  simp;ring

/-- Uniform bound on the per-tilt price when `ρ' ≤ ρ₀ < 1`. -/
theorem crossT_le {k l p:ℕ} (P:ProbabilityMeasure (Vec p)) (a β σ h:ℝ) (j:Fin p) {L:ℝ}
    (cap:∀y,|rowG a β σ h j y|≤L) (M ρ b s d:ℝ) (n:ℕ) (w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ)
    {ρ₀ S:ℝ} (hb:0<b) (hρ0:0≤ρ) (hρ₀:ρ₀<1) (Mn:0≤M)
    (hρ':ρ+2*exp (2*L)*(∫x,|rowG a β σ h j x| ∂(P:Measure (Vec p)))≤ρ₀)
    (hS:6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a+β| *((M+1+2*(M+1))/2))^2≤S) (sd:0≤|s|+d)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x) :
    crossT P a β σ h j cap M ρ b s d n w₁ w₂≤
      48/43*(√3*√(π/((1-ρ₀^2)/(8*b^2))))*
        (3*((∫x,w₁ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) k)+
          (∫y,w₂ y ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) l))+
          4*(|s|+d)*S)+2*(96/43*(ρ₀^k+ρ₀^l)):=by
  unfold crossT
  simp only
  set ρ':=ρ+2*exp (2*L)*(∫x,|rowG a β σ h j x| ∂(P:Measure (Vec p)))
  have r0:0≤ρ':=by
    have:0≤∫x,|rowG a β σ h j x| ∂(P:Measure (Vec p)):=integral_nonneg fun _=>abs_nonneg _
    positivity
  have K1:√(π/((1-ρ'^2)/(8*b^2)))≤√(π/((1-ρ₀^2)/(8*b^2))):=by
    apply Real.sqrt_le_sqrt
    have q1:ρ'^2≤ρ₀^2:=pow_le_pow_left₀ r0 hρ' 2
    have q2:ρ₀^2<1:=by nlinarith
    have q3:0<1-ρ'^2:=by linarith
    have q4:0<(1-ρ₀^2)/(8*b^2):=div_pos (by linarith) (by positivity)
    apply div_le_div_of_nonneg_left Real.pi_pos.le q4
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have E1:0≤3*((∫x,w₁ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) k)+
          (∫y,w₂ y ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) l)):=by
    have:0≤∫x,w₁ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) k:=integral_nonneg wn₁
    have:0≤∫x,w₂ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) l:=integral_nonneg wn₂
    positivity
  have S0:0≤6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a+β| *((M+1+2*(M+1))/2))^2:=by
    have:0≤M+1:=by linarith
    positivity
  have pk:ρ'^k≤ρ₀^k:=pow_le_pow_left₀ r0 hρ' k
  have pl:ρ'^l≤ρ₀^l:=pow_le_pow_left₀ r0 hρ' l
  have inner:=add_le_add_left (mul_le_mul_of_nonneg_left hS (by positivity:(0:ℝ)≤4*(|s|+d))) (3*((∫x,w₁ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) k)+
          (∫y,w₂ y ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) l)))
  have I0:0≤3*((∫x,w₁ x ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) k)+
          (∫y,w₂ y ∂sample (rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap) l))+
          4*(|s|+d)*(6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a+β| *((M+1+2*(M+1))/2))^2):=by positivity
  have Kc:48/43*(√3*√(π/((1-ρ'^2)/(8*b^2))))≤48/43*(√3*√(π/((1-ρ₀^2)/(8*b^2)))):=by gcongr
  have m1:=mul_le_mul Kc inner I0 (by positivity)
  have m2:2*(96/43*(ρ'^k+ρ'^l))≤2*(96/43*(ρ₀^k+ρ₀^l)):=by gcongr
  linarith

/-- The diagonal-tilt mgf exponent at `a = s/m`, `β = s²/m²` (`m = √N`). -/
theorem mgf_exponent_le {m s h L Z0 M B σ:ℝ} (mp:0<m) (s1:1≤s) (sh:s≤h) (cube:s^3≤m)
    (lever:(s/m)*h≤L) (bias:s*m/h^3≤Z0) (Mn:0≤M) (Bn:0≤B) (hσ:σ=1 ∨ σ=-1) :
    m^2*((s/m)^2/2+|s/m| * (M/h^3)+|σ*(s^2/m^2)| * (M/h^2)+
      (2*|s/m| * |σ*(s^2/m^2)|+(σ*(s^2/m^2))^2/2+4*B*(|s/m|^3+|σ*(s^2/m^2)|^3*(h^2+1)))*(1+M))≤
    s^2/2+(M*Z0+M+(5/2+4*B*(L^2+2))*(1+M)):=by
  have sp:0<s:=by linarith
  have hp:0<h:=by linarith
  have aa:|s/m|=s/m:=abs_of_pos (div_pos sp mp)
  have bb:|σ*(s^2/m^2)|=s^2/m^2:=by
    rcases hσ with h1|h1 <;> subst h1 <;> simp [abs_of_pos (div_pos (pow_pos sp 2) (pow_pos mp 2))]
  have b2:(σ*(s^2/m^2))^2=(s^2/m^2)^2:=by rw [← sq_abs, bb]
  rw [aa,bb,b2]
  have e1:m^2*((s/m)^2/2)=s^2/2:=by field_simp;ring
  have e2:m^2*(s/m*(M/h^3))=M*(s*m/h^3):=by field_simp;ring
  have e3:m^2*(s^2/m^2*(M/h^2))=M*(s^2/h^2):=by field_simp;ring
  have e4:m^2*(2*(s/m)*(s^2/m^2))=2*(s^3/m):=by field_simp;ring
  have e5:m^2*((s^2/m^2)^2/2)=(s^4/m^2)/2:=by field_simp;ring
  have e6:m^2*(s/m)^3=s^3/m:=by field_simp;ring
  have e7:m^2*((s^2/m^2)^3*(h^2+1))=(s^6/m^2)*(h^2/m^2+1/m^2):=by field_simp;ring
  have expand:m^2*((s/m)^2/2+s/m*(M/h^3)+s^2/m^2*(M/h^2)+
      (2*(s/m)*(s^2/m^2)+(s^2/m^2)^2/2+4*B*((s/m)^3+(s^2/m^2)^3*(h^2+1)))*(1+M))=
      m^2*((s/m)^2/2)+m^2*(s/m*(M/h^3))+m^2*(s^2/m^2*(M/h^2))+
      (m^2*(2*(s/m)*(s^2/m^2))+m^2*((s^2/m^2)^2/2)+4*B*(m^2*(s/m)^3+m^2*((s^2/m^2)^3*(h^2+1))))*(1+M):=by ring
  rw [expand,e1,e2,e3,e4,e5,e6,e7]
  have m1:1≤m:=le_trans (one_le_pow₀ s1) cube
  have c3:s^3/m≤1:=(div_le_one mp).mpr cube
  have s6:s^6≤m^2:=by
    have q:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤s^3) cube 2
    calc s^6=(s^3)^2:=by ring
      _ ≤ m^2:=q
  have s4:s^4≤s^6:=pow_le_pow_right₀ s1 (by norm_num)
  have c4:s^4/m^2≤1:=(div_le_one (by positivity)).mpr (s4.trans s6)
  have c6:s^6/m^2≤1:=(div_le_one (by positivity)).mpr s6
  have hs2:s^2/h^2≤1:=(div_le_one (by positivity)).mpr (pow_le_pow_left₀ sp.le sh 2)
  have hl:h^2/m^2≤L^2:=by
    have q:(s/m*h)^2≤L^2:=pow_le_pow_left₀ (by positivity) lever 2
    have r:h^2/m^2≤(s/m*h)^2:=by
      rw [mul_pow,div_pow]
      have:1≤s^2:=one_le_pow₀ s1
      have:0≤h^2/m^2:=by positivity
      calc h^2/m^2=1*(h^2/m^2):=by ring
        _ ≤ s^2*(h^2/m^2):=by gcongr
        _ = s^2/m^2*h^2:=by ring
    linarith
  have im:1/m^2≤1:=(div_le_one (by positivity)).mpr (one_le_pow₀ m1)
  have t6:(s^6/m^2)*(h^2/m^2+1/m^2)≤L^2+1:=by
    have:0≤h^2/m^2+1/m^2:=by positivity
    calc (s^6/m^2)*(h^2/m^2+1/m^2)≤1*(h^2/m^2+1/m^2):=by gcongr
      _ ≤ L^2+1:=by linarith
  have k1:M*(s*m/h^3)≤M*Z0:=mul_le_mul_of_nonneg_left bias Mn
  have k2:M*(s^2/h^2)≤M:=mul_le_of_le_one_right Mn hs2
  have inner:2*(s^3/m)+(s^4/m^2)/2+4*B*(s^3/m+(s^6/m^2)*(h^2/m^2+1/m^2))≤5/2+4*B*(L^2+2):=by
    have:s^3/m+(s^6/m^2)*(h^2/m^2+1/m^2)≤L^2+2:=by linarith
    have:=mul_le_mul_of_nonneg_left this (by positivity:(0:ℝ)≤4*B)
    linarith
  have:=mul_le_mul_of_nonneg_right inner (by linarith:(0:ℝ)≤1+M)
  linarith only [this,k1,k2]

set_option maxHeartbeats 4000000 in
/-- **Rate form of the floor-free two-half crossing.** For fixed class constants and data
Cramér constants `(b, ρ)`, with `ρ₀ = (1+ρ)/2` and `μ_±` the two diagonal tilts,
`P(|col_j − s| ≤ W ≤ 1/s) ≤ C e^{−s²/2}(Σ_± (μ_± w₁ + μ_± w₂) + s³/N + ρ₀^k + ρ₀^l + N/(s h⁴))`. -/
theorem two_half_rate {M L Z0 b ρ:ℝ} (Mn:0≤M) (Ln:0≤L) (hb:0<b) (hρ0:0≤ρ) (hρ1:ρ<1) :
    ∃ρ₁ C:ℝ,0<ρ₁ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(j:Fin p),
    (∀bt t:ℝ,b≤|t|→‖∫y,Complex.exp (↑(t*WildTangentStrip.tangentValue bt (y j))*Complex.I)
        ∂(P:Measure (Vec p))‖ ≤ ρ) →
    ∀{s h:ℝ},3≤s → s^3/sqrt ((k+l:ℕ):ℝ)≤ρ₁ → s≤h → (s/sqrt ((k+l:ℕ):ℝ))*h≤L →
    s*sqrt ((k+l:ℕ):ℝ)/h^3≤Z0 →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let μ:=fun (i:ℕ) (σ:ℝ)=>(sample P i).tilted
      (fun x=>∑r,rowG (s/sqrt (N:ℝ)) (s^2/(N:ℝ)) σ h j (x r))
    let W:=fun x:Rows N p=>w₁ (WildTangentStrip.halves k l x).1+w₂ (WildTangentStrip.halves k l x).2
    (∀σ:ℝ,(σ=1 ∨ σ=-1)→Integrable w₁ (μ k σ) ∧ Integrable w₂ (μ l σ)) →
    (sample P N).real {x| |column x j-s|≤W x ∧ W x≤1/s}≤
      C*exp (-(s^2)/2)*(((∫x,w₁ x ∂μ k 1)+(∫x,w₂ x ∂μ l 1)+(∫x,w₁ x ∂μ k (-1))+(∫x,w₂ x ∂μ l (-1)))+
        s^3/N+(((1+ρ)/2)^k+((1+ρ)/2)^l)+N/(s*h^4)):=by
  obtain ⟨τm,Cm,τp,Cn,mills⟩:=observed_iid_coordinate_mills Mn
  set L':=L+L^2+1 with hL'
  have L'n:0≤L':=by positivity
  set ρ₀:=(1+ρ)/2 with hρ₀
  have ρ₀1:ρ₀<1:=by rw [hρ₀];linarith only [hρ1]
  set B:=(4+exp 1)*exp L' with hB
  have Bn:0≤B:=by positivity
  set U:=M*Z0+M+(5/2+4*B*(L^2+2))*(1+M) with hU
  set K₀:=48/43*(√3*√(π/((1-ρ₀^2)/(8*b^2)))) with hK₀
  have K₀n:0≤K₀:=by positivity
  set A₁:=6*exp (2*L')*(M+1) with hA₁
  set A₂:=18*exp (2*L')^2*(M+1)^2 with hA₂
  set ρ₁:=min 1 (min (τm/16) ((1-ρ)/(12*exp (2*L')))) with hρ₁
  have ρ₁p:0<ρ₁:=by
    rw [hρ₁];apply lt_min one_pos (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  set C:=exp (1+U)*(3*K₀+16*K₀*(A₁+A₂)+384/43)+2*exp 3*Cm*M+1 with hC
  have Cp:0<C:=by rw [hC];positivity
  refine ⟨ρ₁,C,ρ₁p,Cp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ K data j hcr s h s3 range sh lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ N μ W wi
  clear_value C ρ₁ A₂ A₁ K₀ U B
  have sp:0<s:=by linarith only [s3]
  have s1:1≤s:=by linarith only [s3]
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<sqrt (N:ℝ):=sqrt_pos.mpr np
  have ms:(sqrt (N:ℝ))^2=N:=sq_sqrt np.le
  have r1:ρ₁≤1:=by rw [hρ₁];exact min_le_left _ _
  have r2:ρ₁≤τm/16:=by rw [hρ₁];exact (min_le_right _ _).trans (min_le_left _ _)
  have r3:ρ₁≤(1-ρ)/(12*exp (2*L')):=by rw [hρ₁];exact (min_le_right _ _).trans (min_le_right _ _)
  have cube:s^3≤sqrt (N:ℝ):=(div_le_one mp).mp (range.trans r1)
  have s3c:s≤s^3:=le_self_pow₀ s1 (by norm_num)
  have sm:s≤sqrt (N:ℝ):=s3c.trans cube
  have hh:0<h:=by linarith only [sh,sp]
  have aρ:s/sqrt (N:ℝ)≤ρ₁:=(div_le_div_of_nonneg_right s3c mp.le).trans range
  have β1:s^2/(N:ℝ)≤s/sqrt (N:ℝ):=by
    have e:(s/sqrt (N:ℝ))^2=s^2/(N:ℝ):=by rw [div_pow,ms]
    have an0:0≤s/sqrt (N:ℝ):=by positivity
    rw [← e];nlinarith only [aρ,r1,an0]
  have βle1:s^2/(N:ℝ)≤1:=β1.trans (aρ.trans r1)
  have βh:s^2/(N:ℝ)*h^2=(s/sqrt (N:ℝ)*h)^2:=by rw [mul_pow,div_pow,ms]
  have lev:∀σ:ℝ,(σ=1 ∨ σ=-1)→∀y:ℝ,
      |(s/sqrt ((k+l:ℕ):ℝ))*cut h y+σ*(s^2/((k+l:ℕ):ℝ))*(cut h y^2-1)|≤L':=by
    intro σ hσ y
    have c:|cut h y|≤h:=abs_cut_cap hh.le y
    have c2:cut h y^2≤h^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) c 2
    have an:0≤s/sqrt (N:ℝ):=by positivity
    have bn:0≤s^2/(N:ℝ):=by positivity
    have t1:|(s/sqrt (N:ℝ))*cut h y|≤L:=by rw [abs_mul,abs_of_nonneg an];exact (mul_le_mul_of_nonneg_left c an).trans lever
    have s1':|σ|=1:=by rcases hσ with e|e <;> subst e <;> norm_num
    have t2:|σ*(s^2/(N:ℝ))*(cut h y^2-1)|≤L^2+1:=by
      rw [abs_mul,abs_mul,s1',one_mul,abs_of_nonneg bn]
      have q:|cut h y^2-1|≤h^2+1:=by rw [abs_le];constructor <;> nlinarith only [sq_nonneg (cut h y),c2,sq_nonneg h]
      have q2:(s/sqrt (N:ℝ)*h)^2≤L^2:=pow_le_pow_left₀ (by positivity) lever 2
      calc s^2/(N:ℝ)*|cut h y^2-1|≤s^2/(N:ℝ)*(h^2+1):=mul_le_mul_of_nonneg_left q bn
        _ = s^2/(N:ℝ)*h^2+s^2/(N:ℝ):=by ring
        _ ≤ L^2+1:=by rw [βh];linarith only [q2,βle1]
    exact (abs_add _ _).trans (by rw [hL'];linarith only [t1,t2])
  have n4:4≤k+l:=by
    have q:(3:ℝ)^3≤s^3:=pow_le_pow_left₀ (by norm_num) s3 3
    have q2:(27:ℝ)^2≤(N:ℝ):=by rw [← ms];exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have:(4:ℝ)≤(N:ℝ):=by linarith only [q2]
    exact_mod_cast this
  set t:=s-3/s with ht
  have st:t≤s:=by rw [ht];linarith only [show 0≤3/s by positivity]
  have s2nine:(3:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) s3 2
  have tlo:s/2≤t:=by rw [ht,le_sub_iff_add_le,←le_sub_iff_add_le'];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
  have t1:1≤t:=(show 1≤s/2 by linarith only [s3]).trans tlo
  clear_value t
  have tp:0<t:=by linarith only [t1]
  have range':2*((1+(s-3/s))^3/sqrt ((k+l:ℕ):ℝ))≤τm:=by
    have u:(1+t)^3≤(2*s)^3:=pow_le_pow_left₀ (by linarith) (by linarith) 3
    have v:=div_le_div_of_nonneg_right u mp.le
    have eq:(2*s)^3/sqrt (N:ℝ)=8*(s^3/sqrt (N:ℝ)):=by ring
    rw [eq] at v
    rw [← ht];change 2*((1+t)^3/sqrt (N:ℝ))≤τm
    linarith only [v,range,r2]
  have hρ':∀σ:ℝ,(σ=1 ∨ σ=-1)→ρ+2*exp (2*L')*(∫x,|rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j x|
        ∂(P:Measure (Vec p)))≤ρ₀:=by
    intro σ hσ
    have q:=rowG_abs_int P data j hh.le (by positivity : (0:ℝ)≤s/sqrt (N:ℝ)) (by positivity : (0:ℝ)≤s^2/(N:ℝ)) hσ
    have q2:(∫x,|rowG (s/sqrt (N:ℝ)) (s^2/(N:ℝ)) σ h j x| ∂(P:Measure (Vec p)))≤3*ρ₁:=by
      change _≤_ at q; linarith only [q,β1,aρ]
    have e:0<exp (2*L'):=exp_pos _
    have q3:2*exp (2*L')*(3*ρ₁)≤(1-ρ)/2:=by
      have:=mul_le_mul_of_nonneg_left r3 (by positivity:(0:ℝ)≤6*exp (2*L'))
      have eq:6*exp (2*L')*((1-ρ)/(12*exp (2*L')))=(1-ρ)/2:=by field_simp;ring
      linarith only [this,eq]
    have:=mul_le_mul_of_nonneg_left q2 (by positivity:(0:ℝ)≤2*exp (2*L'))
    change ρ+2*exp (2*L')*(∫x,|rowG (s/sqrt (N:ℝ)) (s^2/(N:ℝ)) σ h j x| ∂(P:Measure (Vec p)))≤ρ₀
    rw [hρ₀];linarith only [this,q3]
  have wi':∀σ:ℝ,∀hσ:(σ=1 ∨ σ=-1),
      Integrable w₁ (sample (rowTilt P (rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j)
        (rowG_measurable _ _ _ _ j) (fun y=>lev σ hσ (y j))) k) ∧
      Integrable w₂ (sample (rowTilt P (rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j)
        (rowG_measurable _ _ _ _ j) (fun y=>lev σ hσ (y j))) l):=by
    intro σ hσ
    rw [← sample_tilt_eq,← sample_tilt_eq];exact wi σ hσ
  have T:=two_half_cramer bal₁ bal₂ P data mills Cn j s3 hh n4 range' lev hb (hcr _) hρ0
    (fun σ hσ=>lt_of_le_of_lt (hρ' σ hσ) ρ₀1) w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi'
  simp only at T
  set a:=s/sqrt (N:ℝ) with ha
  set β:=s^2/(N:ℝ) with hβ
  have an:0≤a:=by positivity
  have bn:0≤β:=by positivity
  -- mgf bounds
  have Zb:∀σ:ℝ,(σ=1 ∨ σ=-1)→(∫x,exp (twoTilt a β σ h j x) ∂sample P N)≤exp (s^2/2+U):=by
    intro σ hσ
    refine (twoTilt_mgf P data j hh (lev σ hσ)).trans (exp_le_exp.mpr ?_)
    have e:=mgf_exponent_le (m:=sqrt (N:ℝ)) (L:=L) (B:=(4+exp 1)*exp L') mp s1 sh cube lever bias Mn (by positivity) hσ
    rw [ms] at e
    rw [hU,hB];exact e
  -- price bounds
  set S:=(A₁+A₂*s^2)/(N:ℝ) with hS
  have Sb:6*exp (2*L')*(M+1)/(N:ℝ)+2*(exp (2*L')*|a+β| *((M+1+2*(M+1))/2))^2≤S:=by
    rw [abs_of_nonneg (by positivity)]
    have ab:a+β≤2*a:=by rw [ha,hβ];linarith only [β1]
    have q:(a+β)^2≤4*(s^2/(N:ℝ)):=by
      have:=pow_le_pow_left₀ (by positivity) ab 2
      have e2:(2*a)^2=4*(s^2/(N:ℝ)):=by rw [ha,mul_pow,div_pow,ms];ring
      linarith only [this,e2]
    have k:=mul_le_mul_of_nonneg_left q (by positivity:(0:ℝ)≤(9/2)*exp (2*L')^2*(M+1)^2)
    have lhs:6*exp (2*L')*(M+1)/(N:ℝ)+2*(exp (2*L')*(a+β)*((M+1+2*(M+1))/2))^2=
        A₁/(N:ℝ)+(9/2)*exp (2*L')^2*(M+1)^2*(a+β)^2:=by rw [hA₁];ring
    have rhs:S=A₁/(N:ℝ)+(9/2)*exp (2*L')^2*(M+1)^2*(4*(s^2/(N:ℝ))):=by rw [hS,hA₂];ring
    rw [lhs,rhs];linarith only [k]
  have Xb:∀σ:ℝ,∀hσ:(σ=1 ∨ σ=-1),crossT P a β σ h j (fun y=>lev σ hσ (y j)) M ρ b s (1/s) N w₁ w₂≤
      K₀*(3*((∫x,w₁ x ∂μ k σ)+(∫y,w₂ y ∂μ l σ))+4*(|s|+1/s)*S)+2*(96/43*(ρ₀^k+ρ₀^l)):=by
    intro σ hσ
    have c:=crossT_le P a β σ h j (fun y=>lev σ hσ (y j)) M ρ b s (1/s) N w₁ w₂ hb hρ0 ρ₀1 Mn
      (hρ' σ hσ) Sb (by positivity) wn₁ wn₂
    rw [← sample_tilt_eq,← sample_tilt_eq,← hK₀] at c
    exact c
  -- Large
  have Lg:(N:ℝ)*(M/h^4)*(Cm*exp (-(t^2)/2)/t)≤2*exp 3*Cm*M*exp (-(s^2)/2)*((N:ℝ)/(s*h^4)):=by
    have tail:exp (-(t^2)/2)≤exp 3*exp (-(s^2)/2):=by
      rw [←exp_add];apply exp_le_exp.mpr
      have eq:t^2=s^2-6+(3/s)^2:=by rw [ht];field_simp;ring
      linarith only [eq,sq_nonneg (3/s)]
    have inv:1/t≤2/s:=by rw [div_le_div_iff₀ tp sp];linarith only [tlo]
    have w:Cm*exp (-(t^2)/2)/t≤Cm*(exp 3*exp (-(s^2)/2))*(2/s):=by
      rw [div_eq_mul_one_div];exact mul_le_mul (mul_le_mul_of_nonneg_left tail Cn) inv (by positivity) (by positivity)
    have hc:0≤(N:ℝ)*(M/h^4):=by positivity
    refine (mul_le_mul_of_nonneg_left w hc).trans (le_of_eq ?_)
    field_simp;ring
  -- assemble
  set z:=exp (-(s^2)/2) with hz
  set Ep:=(∫x,w₁ x ∂μ k 1)+(∫y,w₂ y ∂μ l 1) with hEp
  set Em:=(∫x,w₁ x ∂μ k (-1))+(∫y,w₂ y ∂μ l (-1)) with hEm
  have Epn:0≤Ep:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  have Emn:0≤Em:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  set R:=ρ₀^k+ρ₀^l with hR
  have ρ₀n:0≤ρ₀:=by rw [hρ₀];linarith only [hρ0]
  have Rn:0≤R:=by positivity
  set Q:=s^3/(N:ℝ) with hQ
  have Qn:0≤Q:=by positivity
  set Lr:=(N:ℝ)/(s*h^4) with hLr
  have Lrn:0≤Lr:=by positivity
  have A₁n:0≤A₁:=by rw [hA₁];positivity
  have A₂n:0≤A₂:=by rw [hA₂];positivity
  have sS:4*(|s|+1/s)*S≤8*(A₁+A₂)*Q:=by
    rw [abs_of_pos sp,hS,hQ]
    have e1:1/s≤s:=by rw [div_le_iff₀ sp];nlinarith only [s1]
    have k1:A₁*s≤A₁*s^3:=mul_le_mul_of_nonneg_left s3c A₁n
    have k2:(s+1/s)*(A₁+A₂*s^2)≤2*s*(A₁+A₂*s^2):=mul_le_mul_of_nonneg_right (by linarith only [e1]) (by positivity)
    have k4:2*s*(A₁+A₂*s^2)=2*(A₁*s)+2*A₂*s^3:=by ring
    have k5:4*(s+1/s)*((A₁+A₂*s^2)/(N:ℝ))=(4*((s+1/s)*(A₁+A₂*s^2)))/(N:ℝ):=by ring
    have k6:8*(A₁+A₂)*(s^3/(N:ℝ))=(8*(A₁+A₂)*s^3)/(N:ℝ):=by ring
    rw [k5,k6]
    apply div_le_div_of_nonneg_right _ np.le
    linarith only [k1,k2,k4]
  set Yp:=K₀*(3*Ep)+K₀*(8*(A₁+A₂)*Q)+2*(96/43*R) with hYp
  set Ym:=K₀*(3*Em)+K₀*(8*(A₁+A₂)*Q)+2*(96/43*R) with hYm
  have Xp:=(Xb 1 (Or.inl rfl)).trans (show _≤Yp by
    rw [hYp];have:=mul_le_mul_of_nonneg_left sS K₀n;linarith only [this])
  have Xm:=(Xb (-1) (Or.inr rfl)).trans (show _≤Ym by
    rw [hYm];have:=mul_le_mul_of_nonneg_left sS K₀n;linarith only [this])
  have Ypn:0≤Yp:=by rw [hYp];positivity
  have Ymn:0≤Ym:=by rw [hYm];positivity
  have Zp:=Zb 1 (Or.inl rfl)
  have Zm:=Zb (-1) (Or.inr rfl)
  have z0p:0≤∫x,exp (twoTilt a β 1 h j x) ∂sample P N:=integral_nonneg fun _=>(exp_pos _).le
  have z0m:0≤∫x,exp (twoTilt a β (-1) h j x) ∂sample P N:=integral_nonneg fun _=>(exp_pos _).le
  have Pp:=(mul_le_mul_of_nonneg_left Xp z0p).trans (mul_le_mul_of_nonneg_right Zp Ypn)
  have Pm:=(mul_le_mul_of_nonneg_left Xm z0m).trans (mul_le_mul_of_nonneg_right Zm Ymn)
  have G:exp (1-s^2)*exp (s^2/2+U)=exp (1+U)*z:=by rw [hz,←exp_add,←exp_add];congr 1;ring
  rw [ht] at Lg
  have main:=T.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add Pp Pm) (exp_pos _).le) Lg)
  refine main.trans ?_
  have eq1:exp (1-s^2)*(exp (s^2/2+U)*Yp+exp (s^2/2+U)*Ym)=exp (1+U)*z*(Yp+Ym):=by
    rw [show exp (1-s^2)*(exp (s^2/2+U)*Yp+exp (s^2/2+U)*Ym)=(exp (1-s^2)*exp (s^2/2+U))*(Yp+Ym) by ring,G]
  rw [eq1]
  have G0n:0≤exp (1+U):=(exp_pos _).le
  have zn:0≤z:=(exp_pos _).le
  have m1:=mul_nonneg G0n (by positivity:(0:ℝ)≤16*K₀*(A₁+A₂))
  have m2:=mul_nonneg G0n (by positivity:(0:ℝ)≤3*K₀)
  have m3:=mul_nonneg G0n (by norm_num:(0:ℝ)≤384/43)
  have m4:=mul_nonneg (mul_nonneg (by positivity:(0:ℝ)≤2*exp 3) Cn) Mn
  have dC:C=exp (1+U)*(3*K₀)+exp (1+U)*(16*K₀*(A₁+A₂))+exp (1+U)*(384/43)+2*exp 3*Cm*M+1:=by rw [hC];ring
  have c1:exp (1+U)*(3*K₀)≤C:=by linarith only [dC,m1,m3,m4]
  have c2:exp (1+U)*(16*K₀*(A₁+A₂))≤C:=by linarith only [dC,m2,m3,m4]
  have c3:exp (1+U)*(384/43)≤C:=by linarith only [dC,m1,m2,m4]
  have c4:2*exp 3*Cm*M≤C:=by linarith only [dC,m1,m2,m3]
  have expand:exp (1+U)*z*(Yp+Ym)+2*exp 3*Cm*M*z*Lr=
      z*((exp (1+U)*(3*K₀))*(Ep+Em)+(exp (1+U)*(16*K₀*(A₁+A₂)))*Q+(exp (1+U)*(384/43))*R+(2*exp 3*Cm*M)*Lr):=by
    rw [hYp,hYm];ring
  rw [expand]
  have hsum:=add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right c1 (add_nonneg Epn Emn))
    (mul_le_mul_of_nonneg_right c2 Qn)) (mul_le_mul_of_nonneg_right c3 Rn)) (mul_le_mul_of_nonneg_right c4 Lrn)
  have fin:=mul_le_mul_of_nonneg_left hsum zn
  refine fin.trans (le_of_eq ?_)
  rw [hEm];ring
end Section813
end OrdinaryWildThreeHalves
