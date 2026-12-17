import SelfNormalized.Section817MotionPrice
import SelfNormalized.Section816MeansLin
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section813
open SelfNormalized.WildCube (curve)
variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U L V g:ℝ}
variable {H:Matrix (Fin p) (Fin p) ℝ}

/-- Normalization for the linearized correlation shift. -/
def driver (n:ℕ) (P:ProbabilityMeasure (Vec p)) (H:Matrix (Fin p) (Fin p) ℝ)
    (g:ℝ) (y:Vec p) := linH0Row n P H g y / (√(logSize n p)/√n)

theorem driver_score [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p) :
    Score P (driver n P H g) L := by
  have d:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h:=(linH0Row_moment data n H g).div (√(logSize n p)/√n)
  refine ⟨h.meas,h.integrable,h.mean,⟨h.meas.pow_const _,fun _=>sq_nonneg _,h.sq.integrable,
    h.sq.le.trans ?_⟩⟩
  rw [div_pow,sq_sqrt d.le,sq_sqrt np.le,div_div_div_cancel_right₀ np.ne']
  exact (div_le_iff₀ d).mpr bd

theorem driver_eq [NeZero n] [NeZero p] (x:Rows n p) :
    √(logSize n p)*offset (driver n P H g) x=OrdinaryWildThreeHalves.Section811.rowSumH (linH0Row n P H g) x := by
  have d:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  unfold offset driver OrdinaryWildThreeHalves.Section811.rowSumH
  rw [←sum_div];field_simp;linear_combination √(logSize n p)*(∑i,linH0Row n P H g (x i)) * sq_sqrt np.le

structure Test (n p m:ℕ) (V:ℝ) where
  index : Fin m → Fin p
  b : Fin m→ℂ
  s : ℝ
  ib : ∀j,(b j).re=0
  ub : tangentRadius b s≤V*(1+(m:ℝ))*√(logSize n p)

def Test.freq [NeZero n] [NeZero p] (f:Test n p m V) : Frequency n p m V where
  index:=f.index
  b:=f.b
  s:=f.s
  a:=(∑j,f.b j)*(√(logSize n p):ℂ)
  ib:=f.ib
  ia:=by simp [Complex.mul_re,Complex.re_sum,f.ib]
  ub:=f.ub
  ua:=by
    have hb:‖∑j,f.b j‖≤V*(1+(m:ℝ))*√(logSize n p):=
      (norm_sum_le ..).trans ((le_add_of_nonneg_right (sqrt_nonneg _)).trans f.ub)
    have r:=zero_le_one.trans (logSize_ge_one n p)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)).trans ?_
    rw [mul_assoc,←sq,sq_sqrt r, sq,←mul_assoc]
    have pos:0≤V*(1+(m:ℝ)):=nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb)
      (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right pos (by simp)) r

def discrepancy (P:ProbabilityMeasure (Vec p)) (H:Matrix (Fin p) (Fin p) ℝ)
    (g:ℝ) (f:Test n p m V) :=
  (∫x,Complex.exp ((∑j,f.b j)*(OrdinaryWildThreeHalves.Section811.rowSumH (linH0Row n P H g) x:ℂ))*
    observedCF f.b f.s f.index x ∂sample P n) -
      ∫x,observedCF f.b f.s f.index x ∂sample P n

theorem discrepancy_eq [NeZero n] [NeZero p] (f:Test n p m V):
    discrepancy P H g f=change n P (driver n P H g) f.b f.s f.index f.freq.a:=by
  simp only [discrepancy,change,Test.freq,mul_assoc,←Complex.ofReal_mul,driver_eq]

/-- Correlation fluctuation in the recomputed tangent statistic. The
matrix H need not be diagonal or supported on the tested subset. -/
theorem correlation_cubic [NeZero n] [NeZero p] {A:Matrix (Fin p) (Fin p) ℝ}
    {η s z:ℝ} (data:dataClass P M κ U)
    (fac:∀i j:Fin p,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p) (mn:0≤M) (ln:0≤L) (vn:0≤V)
    (f:∀J:Finset (Fin p), Test n p J.card V) :
    (∑J, weight A s z J * ‖discrepancy P H g (f J)‖) ≤
      powerPrice U η z * toll V V (L+2+2*M) * (logSize n p^3/n) := by
  simp_rw [discrepancy_eq]
  exact all_cubic data fac up ep zn central (driver_score data bd) mn ln vn (fun J=>(f J).freq)

end OrdinaryWildThreeHalves.EvenFit.Motion
