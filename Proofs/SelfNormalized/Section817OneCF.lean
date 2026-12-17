import SelfNormalized.Section817OneRow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U L:ℝ} {h:Vec p→ℝ}

def rawWave (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (x:Rows n p) :=
  Complex.exp (correction b s)*tensor (F n b s I) x

def leading (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (a:ℂ) :=
  Complex.exp (correction b s)*(n*mean P (fun y=>perturb h (a/n) y*Z n b I y)*
    mean P (F n b s I)^(n-1))

def remainder (n:ℕ) (P:ProbabilityMeasure (Vec p)) (h:Vec p→ℝ)
    (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (a:ℂ) :=
  (∫x,Complex.exp (a*(offset h x:ℂ))*rawWave b s I x ∂sample P n) -
      (∫x,rawWave b s I x ∂sample P n) - leading n P h b s I a

theorem one_cf [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (mn:0≤M) (ln:0≤L) {b:Fin m→ℂ} (im:∀j,(b j).re=0) (s:ℝ) (I:Fin m→Fin p)
    {a:ℂ} (ia:a.re=0) :
    ‖remainder n P h b s I a‖ ≤
      3*(toll ‖a‖ (tangentRadius b s) (price m L M)/n) *
        envelope P (F n b s I) (perturb h (a/n))^(n-2) := by
  let f:=F n b s I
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

  have c1:1≤C:=by unfold C;linarith
  have ca(y):3*‖u y‖^2+‖u y‖*‖f y-1-z y‖≤(3*r^2+2*r*C*v^2)*w y:=by
    obtain ⟨l,t⟩:=imaginary_row im s (rawBlockRow n I y)
    have ps:‖f y-1-z y‖≤C*radius (z y) (d y)^2:=(raw_errors l t).1
    have lo:=ps.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rnon ..) (bd y) 2) cc)
    rw [un,add_mul]
    apply add_le_add
    · rw [mul_pow,←mul_assoc];exact mul_le_mul_of_nonneg_left (wallet_bounds I h y).1 (by positivity)
    refine (mul_le_mul (show r*|h y|≤2*(r*|h y|) from le_mul_of_one_le_left
      (by positivity) (by norm_num)) lo (norm_nonneg _) (by positivity)).trans ?_
    exact (show _=2*r*C*v^2*(|h y| *size (pick I y)^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (wallet_bounds I h y).2.1 (by positivity))
  have cb(y):‖u y*z y‖≤2*r*C*v*w y:=by
    rw [norm_mul,un]
    have lo:‖z y‖≤v*size (pick I y):=(le_add_of_nonneg_right (sqrt_nonneg _)).trans (bd y)
    have hh: r*|h y|≤2*r*C*|h y|:=by
      exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left rn (by norm_num: (1:ℝ)≤2)).trans
        (le_mul_of_one_le_right (by positivity) c1)) (abs_nonneg _)
    refine (mul_le_mul hh lo (norm_nonneg _) (by positivity)).trans ?_
    exact (show _=2*r*C*v*(|h y| *size (pick I y)) by ring).le.trans
      (mul_le_mul_of_nonneg_left (wallet_bounds I h y).2.2.1 (by positivity))
  obtain ⟨um,iu,ui,uz⟩:=perturb_score sc (phase_im ia n)
  have zm:Measurable z:=by unfold z Z linearWave rawBlockRow;fun_prop
  have Tn:0≤price m L M:=by unfold price;positivity
  have e:=(one_row n P f z u (obs_meas n b s I).1 (fun y=>(obs_norm n im s I y).1)
    zm um iu ui uz (wallet_charge sc data I) Tn (A:=3*r^2+2*r*C*v^2) (B:=2*r*C*v)
    (by positivity) (by positivity) ca cb).2
  have eq(x:Rows n p):Complex.exp (a*(offset h x:ℂ))*rawWave b s I x =
      Complex.exp (correction b s)*(Complex.exp (∑i,u (x i))*tensor f x):=by
    have he:a*(offset h x:ℂ)=∑i,u (x i):=by
      simp only [offset,u,perturb,Complex.ofReal_div,Complex.ofReal_natCast,
        Complex.ofReal_sum,←mul_sum];ring
    rw [he,rawWave];unfold f;ring
  unfold remainder
  simp_rw [eq]
  unfold rawWave leading
  rw [integral_const_mul,integral_const_mul,←mul_sub,←mul_sub,norm_mul,correction_unit im,one_mul,
    ←account]
  apply e.trans
  dsimp only
  have Zp:0≤tangentTaylorConstant 0*v^3*price m L M:=mul_nonneg (mul_nonneg cn (by positivity)) Tn
  have en:0≤envelope P (F n b s I) (perturb h (a/n)):=le_max_of_le_left (norm_nonneg _)
  change 0≤tangentTaylorConstant 0 at cn
  dsimp only [v,r] at vn rn Zp
  gcongr
  exact le_add_of_nonneg_right Zp

end OrdinaryWildThreeHalves.EvenFit.Motion
