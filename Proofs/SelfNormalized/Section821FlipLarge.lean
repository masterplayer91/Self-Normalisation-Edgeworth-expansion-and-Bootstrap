import SelfNormalized.Section821FlipJoined
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem flip_large_column {M L Z0 u γ:ℝ} {Y:ℝ} (yn:0≤Y) (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(f:Vec p→ℝ), Score P f Y → projectedGap P 1 u γ → ∀(j:Fin p) {s H:ℝ},3≤s → s^3/sqrt (k+l:ℕ)≤ρ → 0<H → (s/sqrt (k+l:ℕ))*H≤L → s*sqrt (k+l:ℕ)/H^3≤Z0 →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Guard (k+l) Y γ u s f w₁ → Guard (k+l) Y γ u s f w₂ →
    let N:=k+l
    let a:=s/sqrt N
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut H (x i j))
    let μ₂:=(sample P l).tilted (fun x=>∑i,a*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (sample P N).real {x| changed N f s j x ∧ W x≤1/(8*s)} ≤
      C*exp (-(s^2)/2)*((∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)+s^3/N+N/(s*H^4)):=by
  obtain ⟨r,C,rp,Cp,rel⟩:=lower_tilt (L:=L) Mn Zn
  obtain ⟨c,cp,ac⟩:=Moving.intervals yn ln up r0 r1
  let U:=6*exp (2*L)*(M+1)
  let V:=2*(exp (2*L)*((M+2)/2))^2
  let S:=U+V
  let F:=c*(6+12*S)+1
  have un:0≤U:=by dsimp only [U];positivity
  have vn:0≤V:=by dsimp only [V];positivity
  have sn:0≤S:=by dsimp only [S];positivity
  have Fp:0<F:=by dsimp only [F];positivity
  refine ⟨r,C*F,rp,mul_pos Cp Fp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ K data f sc gap j s H hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 N a μ₁ μ₂ W wi₁ wi₂
  let m:=sqrt (N:ℝ)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have sp:0<s:=by linarith
  have s1:1≤s:=by linarith
  have s2:1≤s^2:=one_le_pow₀ s1
  have s3:1≤s^3:=one_le_pow₀ s1
  have lev:|a| * H≤L:=by rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)];exact lever
  have den:0≤1/s:=by positivity
  have hp:0<H:=hpos
  have hm₁:Measurable (fun x:Rows N p=>(halves k l x).1):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have hm₂:Measurable (fun x:Rows N p=>(halves k l x).2):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have wm:Measurable W:=(wm₁.comp hm₁).add (wm₂.comp hm₂)
  let Q:=(sample P N).tilted (fun x=>∑i,a*cut H (x i j))
  let E:Set (Rows N p):={x| changed N f s j x ∧ W x≤1/(8*s)}
  have em:MeasurableSet E:=(changed_meas sc.meas s j).inter (measurableSet_le wm measurable_const)
  have low(x:Rows N p)(hx:x∈E):s-1/s≤column x j:=by
    have zz:|shift N f x|≤1/(2*s):=by
      have sq:=guard_square g1 g2 sp x
      have wc:=(le_div_iff₀ (by positivity:0<8*s)).mp hx.2
      rw [le_div_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow,sq_abs]
      change s*(shift N f x)^2≤2*W x at sq
      nlinarith only [mul_le_mul_of_nonneg_left sq sp.le,wc]
    have hh:=hx.1
    rw [←recover_halves (k:=k) (m:=l) x] at hh zz ⊢
    exact (flip_column (n:=N) rfl _ _ j (g1.square _) (g2.square _) hx.2 hh).1 hs zz
  have z:(sample P N).real E≤C*exp (-(s^2)/2)*(Q.real E+1/N+N/(s*H^4)):=
    rel P data j hs range hp lever bias E em low
  let ev:=(∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let scatter:=6*exp (2*L)*(M+1)/N+2*(exp (2*L)*|a| *((M+2)/2))^2
  have cost:Q.real E≤c*(6*ev+4*(|s|+1/(8*s)+1)*scatter):=
    Moving.flip_observed (d:=1/(8*s)) (n:=N) rfl bal₁ bal₂ P sc data j j hp.le lev (by positivity) cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ g1 g2 wi₁ wi₂
  have e1:1/(8*s)≤s:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [s2])
  have scat:scatter=(U+V*s^2)/N:=by
    dsimp only [scatter];rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)]
    change U/(N:ℝ)+2*(exp (2*L)*(s/m)*((M+2)/2))^2=(U+V*s^2)/N
    rw [←ms];dsimp only [V];ring
  let d:=s^3/(N:ℝ)
  have dn:0≤d:=by dsimp only [d];positivity
  have dd:1/(N:ℝ)≤d:=div_le_div_of_nonneg_right s3 np.le
  have delta:4*(|s|+1/(8*s)+1)*scatter ≤12*S*d:=by
    rw [scat,abs_of_pos sp]
    have hi:U+V*s^2≤S*s^2:=by dsimp only [S];nlinarith only [mul_le_mul_of_nonneg_left s2 un]
    have z:=mul_le_mul (show 4*(s+1/(8*s)+1)≤4*(3*s) by linarith only [e1,s1])
      (div_le_div_of_nonneg_right hi np.le) (by positivity) (by positivity)
    exact z.trans_eq (by dsimp only [d];ring)
  have total:Q.real E+1/N≤F*(ev+d):=by
    apply (add_le_add cost dd).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left delta (6*ev)) cp.le) (le_refl d)).trans
    dsimp only [F]
    nlinarith only [mul_nonneg cp.le dn,mul_nonneg cp.le en,mul_nonneg (mul_nonneg cp.le sn) en,en]
  have F1:1≤F:=by dsimp only [F];linarith only [mul_nonneg cp.le (show 0≤6+12*S by positivity)]
  have large:(N:ℝ)/(s*H^4)≤F*(N/(s*H^4)):=le_mul_of_one_le_left (by positivity) F1
  have fin:Q.real E+1/N+N/(s*H^4)≤F*(ev+d+N/(s*H^4)):=(add_le_add total large).trans_eq (by ring)
  apply z.trans ((mul_le_mul_of_nonneg_left fin (mul_nonneg Cp.le (exp_nonneg _))).trans_eq _)
  dsimp only [d,ev];ring


end OrdinaryWildThreeHalves.EvenFit.Moving
