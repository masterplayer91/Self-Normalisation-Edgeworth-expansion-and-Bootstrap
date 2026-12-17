import SelfNormalized.Section817MotionDecay
import SelfNormalized.Section817OneShift
import SelfNormalized.Section817FitL1
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
variable {p k m n:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s T:ℝ} {h:Vec p→ℝ}

def coef (n p:ℕ) (t:Vec k):= (∑j,t j)*√(logSize n p)

theorem coef_bound (n p:ℕ) (t:Vec k) :
    |coef n p t|≤√(k:ℝ)*√(logSize n p)*√(energy t):=by
  have bd:(∑j,t j)^2≤k*energy t:=by
    simpa [energy] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=t)
  have e:=sqrt_le_sqrt bd
  rw [sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg _)] at e
  rw [coef,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right e (sqrt_nonneg _)).trans_eq (by ring)

def window (k n p:ℕ) (L b ρ T:ℝ) : Prop :=
  2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n ∧
  √(k:ℝ)*√(logSize n p)*(1+L)*T ≤ cushion ρ * n

theorem band_of_window [NeZero n] (t:Vec k) (bp:0<b) (ln:0≤L)
    (w:window k n p L b ρ T) (en:√(energy t)≤T) :
    freqBand n L b ρ (coef n p t) t := by
  let z:=√(k:ℝ)*√(logSize n p)*(1+L)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  have q:|coef n p t/n| *(1+L)≤ z*√(energy t)/n := by
    rw [abs_div,abs_of_pos np,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (coef_bound n p t)
      (by positivity:0≤1+L)) np.le).trans_eq (by unfold z;ring)
  refine ⟨(mul_le_mul_of_nonneg_left q (by positivity:0≤2*b)).trans ?_,q.trans
    ((div_le_iff₀ np).mpr ((mul_le_mul_of_nonneg_left en (by unfold z;positivity)).trans w.2))⟩
  rw [sqrt_div (e_non t),←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ np sp]
  have m:=mul_le_mul_of_nonneg_right w.1 (by positivity : 0≤√(energy t)*√n)
  change 2*b*z*_≤_ at m
  convert m using 1
  · ring
  · linear_combination -cushion ρ*√(energy t)*sq_sqrt np.le

theorem toll_energy {A V r:ℝ} (vn:0≤V) (an:0≤A) (r1:1≤r) :
    toll (V*r) (V*r) A ≤ r^6*toll V V A:=by
  have cn:=Cn
  have ct:0≤tangentTaylorConstant 0:=by unfold tangentTaylorConstant;positivity
  have x:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide:2≤6))
    (by positivity:0≤3*V^2*A)
  have y:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide:3≤6))
    (by positivity:0≤2*V*C*V^2*A)
  have z:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide:4≤6))
    (by positivity:0≤(2*V*C*V*A)^2)
  have q:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by decide:5≤6))
    (by positivity:0≤2*V*C*V*A*(tangentTaylorConstant 0*V^3*A))
  unfold toll;linarith only [x,y,z,q]

def amount (n p k:ℕ) (W L M:ℝ) :=
    (1+(k:ℝ))^10*(toll (6*W) (6*W) (L+2+2*M)*(logSize n p^3/n))

theorem amount_nn [NeZero n] [NeZero p] (k:ℕ) (wo:1≤W) (ln:0≤L) (mn:0≤M) :
    0≤amount n p k W L M:=by
  have wn:=zero_le_one.trans wo
  have tn:=toll_positive (u:=6*W) (v:=6*W) (T:=L+2+2*M)
    (by positivity) (by positivity) (by positivity)
  have dn:=zero_le_one.trans (logSize_ge_one n p)
  unfold amount;positivity


theorem energy_price [NeZero n] [NeZero p] (t:Vec k) (wo:1≤W) (ln:0≤L) (mn:0≤M)
    (sh:|s|≤W*√(logSize n p)):
    toll ‖imag (coef n p t)‖ (tangentRadius (imagVec t) s) (price k L M)/n ≤
      amount n p k W L M * (1+energy t)^6 := by
  have dn:=logSize_ge_one n p
  have d0:=zero_le_one.trans dn
  have d1:=Real.one_le_sqrt.mpr dn
  have wn:=zero_le_one.trans wo
  have r1:1≤1+energy t:=le_add_of_nonneg_right (e_non _)
  have en:=e_non t
  have u:1≤W*√(logSize n p):=wo.trans (le_mul_of_one_le_right wn d1)
  have l:tangentRadius (imagVec t) s ≤ (6*W*(1+energy t))*(1+(k:ℝ))*√(logSize n p):=by
    have eq:imagVec t=contour 0 t:=by funext j;simp [imagVec,imag,contour,waveArgument]
    rw [eq]
    refine (fit_radius 0 t s u (by simp [energy];positivity) sh).trans_eq ?_
    ring
  have a:‖imag (coef n p t)‖ ≤ (6*W*(1+energy t))*(1+(k:ℝ))^2*logSize n p:=by
    have i:‖∑j,imagVec t j‖≤tangentRadius (imagVec t) s :=
      (norm_sum_le ..).trans (le_add_of_nonneg_right (sqrt_nonneg _))
    have eq:imag (coef n p t)=(∑j,imagVec t j)*(√(logSize n p):ℂ):=by
      simp only [imagVec,coef,imag,Complex.ofReal_mul,Complex.ofReal_sum,←sum_mul];ring
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (i.trans l) (sqrt_nonneg _)).trans ?_
    rw [mul_assoc,←sq,sq_sqrt d0]
    gcongr;exact le_self_pow₀ (by simp) (by decide)
  refine (polynomial mn ln (by positivity) (norm_nonneg _) (rad_pos ..) a l).trans ?_
  unfold amount
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (toll_energy (by positivity:0≤6*W) (by positivity:0≤L+2+2*M) r1)
    (by positivity:0≤logSize n p^3/n)) (by positivity:0≤(1+(k:ℝ))^10)) ?_
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.Motion
