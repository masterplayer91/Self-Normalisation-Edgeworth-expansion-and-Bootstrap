import SelfNormalized.Section817Motion
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U L:ℝ} {h:Vec p→ℝ}

def fadeRow (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (a:ℂ):=
  attenuation P (F n b s I) (NegF n b s I) (perturb h (a/n))

def offset (h:Vec p→ℝ) (x:Rows n p):= (∑ i,h (x i))/(n:ℝ)

/-- Difference of actual transformed means with and without the common
sample-dependent shift. No split or independence of the shift is imposed. -/
def change (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (a:ℂ):=
  (∫x,Complex.exp (a*(offset h x:ℂ))*observedCF b s I x ∂sample P n) -
      ∫x,observedCF b s I x ∂sample P n

theorem phase_im {a:ℂ} (ia:a.re=0) (n:ℕ) : (a/(n:ℂ)).re=0 := by
  simp [Complex.div_re,ia]

theorem account [NeZero n] (u v T:ℝ) :
    let a:=u/n
    let b:=v/√n
    let X:=(3*a^2+2*a*C*b^2)*T
    let Y:=2*a*C*b*T
    let Z:=tangentTaylorConstant 0*b^3*T
    (n:ℝ)*(X+Y*(n*(Y+Z)))=toll u v T/n := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  dsimp only [toll]
  generalize he:√(n:ℝ)=e
  have es:e^2=n:=by rw [←he,sq_sqrt np.le]
  have ep:0<e:=by rw [←he];exact sp
  rw [←es];field_simp;ring

theorem moved_cf [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (mn:0≤M) (ln:0≤L) {b:Fin m→ℂ} (im:∀j,(b j).re=0) (s:ℝ) (I:Fin m→Fin p)
    {a:ℂ} (ia:a.re=0) :
    ‖change n P h b s I a‖ ≤
      toll ‖a‖ (tangentRadius b s) (price m L M)/n * fadeRow n P h b s I a^(n-2) := by
  let f:=F n b s I
  let g:=NegF n b s I
  let z:=Z n b I
  let d:=Dq n b s I
  let w:=wallet I h
  let u:=perturb h (a/n)
  let r:=‖a‖/n
  let v:=tangentRadius b s/√n
  let c:=tangentTaylorConstant 0
  have cn:0≤c:=by unfold c tangentTaylorConstant;positivity
  have rn:0≤r:=by unfold r;positivity
  have vn:0≤v:=div_nonneg (rad_pos ..) (sqrt_nonneg _)
  have cc:=Cn
  have un(y):‖u y‖=r*|h y|:=by simp only [u,perturb,norm_mul,norm_div,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,r]
  have bd(y):radius (z y) (d y)≤v*size (pick I y):=raw_rad n b s I y
  have ps(y):‖even (f y) (g y)-1‖≤C*radius (z y) (d y)^2 ∧
      ‖odd (f y) (g y)‖≤C*radius (z y) (d y):=by
    obtain ⟨l,t⟩:=imaginary_row im s (rawBlockRow n I y);exact pair_sizes l t
  have ca(y):3*‖u y‖^2+2*‖u y‖*‖even (f y) (g y)-1‖≤(3*r^2+2*r*C*v^2)*w y:=by
    rw [un,add_mul]
    have lo:=(ps y).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rnon ..) (bd y) 2) cc)
    apply add_le_add
    · rw [mul_pow,←mul_assoc];exact mul_le_mul_of_nonneg_left (wallet_bounds I h y).1 (by positivity)
    refine (mul_le_mul_of_nonneg_left lo (by positivity:0≤2*(r*|h y|))).trans ?_
    exact (show _=2*r*C*v^2*(|h y| *size (pick I y)^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (wallet_bounds I h y).2.1 (by positivity))
  have cb(y):2*‖u y‖*‖odd (f y) (g y)‖≤2*r*C*v*w y:=by
    rw [un]
    have lo:=(ps y).2.trans (mul_le_mul_of_nonneg_left (bd y) cc)
    refine (mul_le_mul_of_nonneg_left lo (by positivity:0≤2*(r*|h y|))).trans ?_
    exact (show _=2*r*C*v*(|h y| *size (pick I y)) by ring).le.trans
      (mul_le_mul_of_nonneg_left (wallet_bounds I h y).2.2.1 (by positivity))
  have cd(y):‖odd (f y) (g y)-z y‖≤(c*v^3)*w y:=by
    obtain ⟨l,t⟩:=imaginary_row im s (rawBlockRow n I y)
    refine ((odd_cubic l t).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rnon ..) (bd y) 3) cn)).trans ?_
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (wallet_bounds I h y).2.2.2 (by positivity)
  obtain ⟨um,iu,ui,uz⟩:=perturb_score sc (phase_im ia n)
  have zm:=Z_mean data n b I
  have fm:=obs_meas n b s I
  have Tn:0≤price m L M:=by unfold price;positivity
  have e:=comparison n P f g z u fm.1 (fun y=>(obs_norm n im s I y).1) fm.2
    (fun y=>(obs_norm n im s I y).2) zm.1 zm.2 um iu ui uz
    (wallet_charge sc data I) Tn (A:=3*r^2+2*r*C*v^2) (B:=2*r*C*v) (D:=c*v^3)
    (by positivity) (by positivity) (by positivity) ca cb cd
  have eq(x:Rows n p):Complex.exp (a*(offset h x:ℂ))*observedCF b s I x =
      Complex.exp (correction b s)*(Complex.exp (∑i,u (x i))*observed f g x):=by
    have he:a*(offset h x:ℂ)=∑i,u (x i):=by
      simp only [offset,u,perturb,Complex.ofReal_div,Complex.ofReal_natCast,
        Complex.ofReal_sum,←mul_sum];ring
    rw [he,observedCF];unfold f g;ring
  unfold change
  simp_rw [eq]
  unfold observedCF
  rw [integral_const_mul, integral_const_mul,←mul_sub,norm_mul,correction_unit im,one_mul,←account]
  exact e

end OrdinaryWildThreeHalves.EvenFit.Motion
