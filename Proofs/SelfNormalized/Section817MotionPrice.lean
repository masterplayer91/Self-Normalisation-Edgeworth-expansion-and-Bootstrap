import SelfNormalized.Section817MotionCF
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

theorem toll_mono {u v T u' v' T':ℝ} (un:0≤u) (vn:0≤v) (tn:0≤T)
    (hu:u≤u') (hv:v≤v') (ht:T≤T') :toll u v T ≤ toll u' v' T':=by
  have cn:=Cn
  have kn:0≤tangentTaylorConstant 0:=by unfold tangentTaylorConstant;positivity
  have :=un.trans hu
  have :=vn.trans hv
  have :=tn.trans ht
  unfold toll
  gcongr

theorem toll_scale {u v T x y:ℝ} (un:0≤u) (_vn:0≤v) (tn:0≤T)
    (xl:1≤x) (yl:1≤y) :
    toll (u*(x*y)^2) (v*(x*y)) (T*x^2) ≤ toll u v T * x^10 * (y^2)^3 := by
  have xn:=zero_le_one.trans xl
  have yn:=zero_le_one.trans yl
  have cn:=Cn
  have f:x^6*y^4≤x^10*y^6:=mul_le_mul (pow_le_pow_right₀ xl (by decide))
    (pow_le_pow_right₀ yl (by decide)) (by positivity) (by positivity)
  have g:=mul_le_mul_of_nonneg_left f (show 0≤(3*u^2+2*u*C*v^2)*T by positivity)
  unfold toll
  linarith only [g]

theorem toll_positive {u v T:ℝ} (un:0≤u) (vn:0≤v) (tn:0≤T) :0≤toll u v T:=by
  have cn:=Cn
  have kn:0≤tangentTaylorConstant 0:=by unfold tangentTaylorConstant;positivity
  unfold toll
  positivity

variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U L V:ℝ} {h:Vec p→ℝ}

theorem polynomial [NeZero n] [NeZero p] (mn:0≤M) (ln:0≤L) (vn:0≤V)
    {u v:ℝ} (un:0≤u) (vn':0≤v)
    (hu:u≤V*(1+(m:ℝ))^2*logSize n p)
    (hv:v≤V*(1+(m:ℝ))*√(logSize n p)) :
    toll u v (price m L M)/n ≤
      (1+(m:ℝ))^10 * (toll V V (L+2+2*M) * (logSize n p^3/n)) := by
  have h1:1≤1+(m:ℝ):=by simp
  have h2:=logSize_ge_one n p
  have hn:=zero_le_one.trans h2
  have hs:1≤√(logSize n p):=Real.one_le_sqrt.mpr h2
  have t:price m L M≤(L+2+2*M)*(1+(m:ℝ))^2:=by
    unfold price
    nlinarith only [Nat.cast_nonneg (α:=ℝ) m,mul_nonneg ln (Nat.cast_nonneg (α:=ℝ) m),
        mul_nonneg mn (Nat.cast_nonneg (α:=ℝ) m),mul_nonneg ln (sq_nonneg (m:ℝ)),
        sq_nonneg (m:ℝ),mn]
  have h0:=toll_scale vn vn (show 0≤L+2+2*M by positivity) h1 hs
  rw [mul_pow (1+(m:ℝ)) _ 2,Real.sq_sqrt hn] at h0
  refine (div_le_div_of_nonneg_right ((toll_mono un vn' (by unfold price;positivity)
    (hu.trans_eq (mul_assoc ..)) (hv.trans_eq (mul_assoc ..)) t).trans h0) (Nat.cast_nonneg n)).trans_eq ?_
  ring

structure Frequency (n p m:ℕ) (V:ℝ) where
  index : Fin m → Fin p
  b : Fin m→ℂ
  s : ℝ
  a : ℂ
  ib : ∀j,(b j).re=0
  ia : a.re=0
  ub : tangentRadius b s≤V*(1+(m:ℝ))*√(logSize n p)
  ua : ‖a‖≤V*(1+(m:ℝ))^2*logSize n p

theorem single_cubic [NeZero n] [NeZero p] (data:dataClass P M κ U) (sc:Score P h L)
    (mn:0≤M) (ln:0≤L) (vn:0≤V) (f:Frequency n p m V) :
    ‖change n P h f.b f.s f.index f.a‖ ≤
      (1+(m:ℝ))^10 * (toll V V (L+2+2*M) * (logSize n p^3/n)) := by
  have nn:=toll_positive (norm_nonneg f.a) (rad_pos f.b f.s)
    (show 0≤price m L M by unfold price;positivity)
  have u:=attenuation_le P (fun y=>(obs_norm n f.ib f.s f.index y).1)
    (fun y=>(obs_norm n f.ib f.s f.index y).2) (fun y=>
      (perturb_score sc (phase_im f.ia n)).2.1 y)
  exact (moved_cf data sc mn ln f.ib f.s f.index f.ia).trans
    ((mul_le_of_le_one_right (div_nonneg nn (Nat.cast_nonneg _))
      (pow_le_one₀ (attenuation_nn ..) u)).trans (polynomial mn ln vn (norm_nonneg _)
        (rad_pos ..) f.ua f.ub))


open SelfNormalized.WildCube (curve)

/-- Simultaneous summation for the observed transform. The Gaussian
weights are outside the Fourier difference in this result. -/
theorem all_cubic [NeZero n] [NeZero p] {A:Matrix (Fin p) (Fin p) ℝ}
    {η s z:ℝ} (data:dataClass P M κ U)
    (fac:∀i j:Fin p,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (sc:Score P h L) (mn:0≤M) (ln:0≤L) (vn:0≤V)
    (f:∀J:Finset (Fin p), Frequency n p J.card V) :
    (∑J, weight A s z J * ‖change n P h (f J).b (f J).s (f J).index (f J).a‖) ≤
      powerPrice U η z * toll V V (L+2+2*M) * (logSize n p^3/n) := by
  have w:(∑J,weight A s z J*(1+(J.card:ℝ))^10)≤powerPrice U η z :=
    weight_power 10 data fac up ep zn central
  have rn:=zero_le_one.trans (logSize_ge_one n p)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w (mul_nonneg
    (toll_positive vn vn (by positivity)) (by positivity)))
  rw [sum_mul];apply sum_le_sum;intro J _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (single_cubic data sc mn ln vn (f J)) (weight_nn zn ..)

end OrdinaryWildThreeHalves.EvenFit.Motion
