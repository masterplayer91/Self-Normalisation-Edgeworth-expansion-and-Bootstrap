import SelfNormalized.Section817OneCF
import SelfNormalized.Section817MotionRho
import SelfNormalized.Section816Outer
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section813
variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U L V g:ℝ}
variable {H:Matrix (Fin p) (Fin p) ℝ}

theorem tangent_identity [NeZero n] (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (x:Rows n p) :
    rawWave b s I x=Complex.exp (∑j,b j*(tangentColumn s (I j) x:ℂ)) := by
  unfold rawWave tensor F plus
  rw [←Complex.exp_sum,←Complex.exp_add]
  congr 1
  unfold Z Dq linearWave quadraticWave rawBlockRow tangentColumn coordinateEmpiricalSquare correction
  simp only [sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun i (j:Fin m)=>b j*(s:ℂ)/2*
    (((x i (I j):ℂ)/(√(n:ℝ):ℂ))^2)),←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have sqn:(√(n:ℝ):ℂ)^2=(n:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [div_pow,sqn,←mul_sum,←sum_div]
  ring

def signal (P:ProbabilityMeasure (Vec p)) (H:Matrix (Fin p) (Fin p) ℝ) (g:ℝ)
    (f:Test n p m V) : ℂ :=
  let q:=fun y=>linH0Row n P H g y
  let r:=fun y=>∑j,f.b j*(y (f.index j):ℂ)
  Complex.exp (correction f.b f.s)*
    ((∑j,f.b j)*mean P (fun y=>(q y:ℂ)*r y)*mean P (F n f.b f.s f.index)^(n-1))

theorem leading_eq [NeZero n] [NeZero p] (f:Test n p m V) :
    leading n P (driver n P H g) f.b f.s f.index f.freq.a=signal P H g f := by
  have dn:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  have np':(n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
  have sn':(√(n:ℝ):ℂ)≠0:=by exact_mod_cast sn.ne'
  have dn':(√(logSize n p):ℂ)≠0:=by exact_mod_cast dn.ne'
  unfold leading signal mean
  dsimp only
  rw [←integral_const_mul,←integral_const_mul]
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  simp only [perturb,driver,Test.freq,Complex.ofReal_div,Z,linearWave,rawBlockRow,
    ←mul_div_assoc,←sum_div]
  field_simp;ring

def shifted (P:ProbabilityMeasure (Vec p)) (H:Matrix (Fin p) (Fin p) ℝ) (g:ℝ)
    (f:Test n p m V) : ℂ :=
  (∫x,Complex.exp (∑j,f.b j*(Section811.outerStat f.s (Section811.rowSumH
    (linH0Row n P H g)) x (f.index j):ℂ)) ∂sample P n) -
  (∫x,Complex.exp (∑j,f.b j*(tangentColumn f.s (f.index j) x:ℂ)) ∂sample P n)

theorem outer_eq [NeZero n] [NeZero p] (f:Test n p m V):
    shifted P H g f-signal P H g f=remainder n P (driver n P H g) f.b f.s f.index f.freq.a:=by
  have pt (x:Rows n p) : Complex.exp (∑j,f.b j*(Section811.outerStat f.s (Section811.rowSumH
    (linH0Row n P H g)) x (f.index j):ℂ)) =
      Complex.exp (f.freq.a*(offset (driver n P H g) x:ℂ))*rawWave f.b f.s f.index x:=by
    have eq(j:Fin p):Section811.outerStat f.s (Section811.rowSumH (linH0Row n P H g)) x j =
        Section811.rowSumH (linH0Row n P H g) x+tangentColumn f.s j x:=by
      rw [←Section811.Bridge.outer_identity]
      unfold Section811.outerStat;ring
    simp only [eq,Complex.ofReal_add,mul_add,sum_add_distrib,←sum_mul,Test.freq,
      tangent_identity,mul_assoc,←Complex.ofReal_mul,driver_eq,Complex.exp_add]
  unfold shifted remainder
  simp_rw [pt,leading_eq,tangent_identity]


theorem single_signed [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p) (mn:0≤M) (ln:0≤L) (vn:0≤V)
    (f:Test n p m V):
    ‖shifted P H g f - signal P H g f‖ ≤
       3*((1+(m:ℝ))^10 * (toll V V (L+2+2*M) * (logSize n p^3/n))) := by
  let h:=driver n P H g
  let u:=perturb h (f.freq.a/n)
  have sc:=driver_score data bd
  have iu:∀y,(u y).re=0:=(perturb_score sc (phase_im f.freq.ia n)).2.1
  have fb(y):‖F n f.b f.s f.index y‖≤1:=(obs_norm n f.ib f.s f.index y).1
  have eu:envelope P (F n f.b f.s f.index) u ≤ 1:=max_le (unit_int _ _ fb)
    (unit_int _ _ (fun y=>(mod_norm u _ iu y).le.trans (fb y)))
  have nn:=toll_positive (norm_nonneg f.freq.a) (rad_pos f.b f.s)
    (show 0≤price m L M by unfold price;positivity)
  rw [outer_eq]
  refine (one_cf data sc mn ln f.ib f.s f.index f.freq.ia).trans ?_
  exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) eu)).trans
    (mul_le_mul_of_nonneg_left (polynomial mn ln vn (norm_nonneg _)
        (rad_pos ..) f.freq.ua f.ub) (by norm_num))

/-- For the one-sided moved statistic, the single-mark term is retained.
The comparison uses all subsets with Gaussian intersection weights. -/
theorem outer_signed_cubic [NeZero n] [NeZero p] {A:Matrix (Fin p) (Fin p) ℝ}
    {η s z:ℝ} (data:dataClass P M κ U)
    (fac:∀i j:Fin p,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:η≤gaussianMaxCDF A s)
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p) (mn:0≤M) (ln:0≤L) (vn:0≤V)
    (f:∀J:Finset (Fin p), Test n p J.card V) :
    (∑J,z^J.card*upperIntersection A J s*‖shifted P H g (f J)-signal P H g (f J)‖) ≤
      exp (((1+z*2^10)^U-1)*(-log η)) * (3*toll V V (L+2+2*M)) * (logSize n p^3/n) := by
  have w:=polynomial_intersection_sum P A data fac up zn ep central 10
  have rn:=zero_le_one.trans (logSize_ge_one n p)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w (mul_nonneg
    (mul_nonneg (by norm_num) (toll_positive vn vn (by positivity))) (by positivity)))
  rw [sum_mul];apply sum_le_sum;intro J _
  refine (mul_le_mul_of_nonneg_left (single_signed data bd mn ln vn (f J))
    (mul_nonneg (pow_nonneg zn _) (show 0≤upperIntersection A J s from measureReal_nonneg))).trans_eq ?_
  ring

end OrdinaryWildThreeHalves.EvenFit.Motion
