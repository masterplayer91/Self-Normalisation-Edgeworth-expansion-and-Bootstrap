import SelfNormalized.Section838Bend
import SelfNormalized.Section838Small
import SelfNormalized.Section838Density
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
def upperCost (κ U η:ℝ) := 1+jointBudget κ U η 0
theorem upper_pos (κ U η:ℝ) : 0<upperCost κ U η:=add_pos_of_pos_of_nonneg one_pos (jnn ..)

structure Calibrated (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (M κ U η c a s f:ℝ) : Prop where
  cen: Central P F M κ U η (height η p) s
  cp: 0<c
  deriv: HasDerivAt (gaussianMaxCDF F) f s
  feq: f=diff P F s
  lower: √(logSize 1 p)/c≤f
  upper: f≤upperCost κ U η*√(logSize 1 p)
  fp: 0<f
  level: calibrationLevel n P F s f⁻¹=a

theorem gaussian_calibration (mn:0≤M) (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2) :
    ∃ c:ℝ,0<c ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ), dataClass P M κ U →
      (∀i j,(∑l,F i l*F j l)=correl P i j) →
      2*η≤a → a≤1-2*η →
      logSize n p^3/n≤tolerance (rootCost M κ U η c) η →
      ∃s f, Calibrated n P F M κ U η c a s f:=by
  obtain ⟨c,cp,sec⟩:=lower_secant up ep eu
  refine ⟨c,cp,?_⟩
  intro n p _ _ P F a law fac lo hi small
  obtain ⟨s,h,d,l,hit⟩:=calibrated_derivative law kp up fac mn ep eu cp sec lo hi n
    (small_regime ep small)
  have lp:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one 1 p))
  exact ⟨s,diff P F s,h,cp,d,rfl,l,h.density_hi,(div_pos lp cp).trans_le l,hit⟩

variable [NeZero p] [NeZero n] {f:ℝ} (w:Calibrated n P F M κ U η c a s f)
include w
theorem Calibrated.normalizations :
    let r:=logSize 1 p
    let D:=logSize n p
    let R:=stretch κ U η c
    let r₁:=R^2*r
    let D₁:=R^2*D
    0<f ∧ 0<r ∧ r≤D ∧ 0<r₁ ∧ r₁≤D₁ ∧ 1≤D₁ ∧
      1+|s|≤ (1+factor η)*√D₁ ∧
      mass (linearArray n P F s f⁻¹) ≤ √r₁ ∧
      responseScale n P F s r ≤ normCost κ U η ∧
      responseScale n P F s r₁ ≤ normCost κ U η ∧
      (f⁻¹*responseScale n P F s r)^2*r ≤ slopeCost κ U η c ^ 2 ∧
      responseScale n P F s r₁*r₁/f ≤ largeCost κ U η c*√D₁:=
  w.cen.scales w.cp w.lower n

def windowCost (κ U η B A:ℝ) := 12*upperCost κ U η*√(markCharge B A)
theorem Calibrated.margins {A:ℝ} (B:ℝ) (ap:0≤A) (bn:0≤b)
    (small:c*windowCost κ U η B A*√b≤1/2):
    let D:=logSize n p
    let r:=logSize 1 p
    let h:=windowCost κ U η B A*√b
    let l:=s-1/√r
    0≤h ∧ l≤s ∧ s-l≤1/√r ∧ 3*h≤2*f*(s-l) ∧
    |s|+h/f ≤ 1+|s| ∧ f*(6*√(markCharge B A*b/D))≤h/2 ∧
    ∀j:ℝ, |j|≤h →
      l≤s+j/f ∧ |gaussianMaxCDF F (s+j/f)-gaussianMaxCDF F s-j| ≤
        bendCost κ U η c (windowCost κ U η B A)*b:=by
  intro D r h l
  have u:=upper_pos κ U η
  have lp:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one 1 p))
  have lo:1≤√r:=by simpa [r] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have mo:=secant_margin (s:=s) w.cp lp w.lower small
  have dd:s-l=1/√r:=sub_sub_cancel _ _
  have hn:0≤h:=by unfold h windowCost;positivity
  have z:0≤1/√r:=by positivity
  have le:h/f≤1/√r:=by
    rw [div_le_iff₀ w.fp,mul_comm (1/√r)]
    change 3*h≤2*f*(s-l) at mo
    rw [dd] at mo
    linarith only [mo,hn]
  refine ⟨hn,sub_le_self _ z,dd.le,mo,?_,?_,?_⟩
  · have t:=le.trans (one_div_le_one_div_of_le zero_lt_one lo)
    linarith only [t]
  · have hi:=w.upper.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_mono n p)) u.le)
    exact mark_margin u.le (by unfold markCharge;positivity) bn w.fp hi
      (zero_lt_one.trans_le (logSize_ge_one n p)) rfl
  · intro j jh
    have lj:=div_le_div_of_nonneg_right (abs_le.mp jh).1 w.fp.le
    rw [neg_div] at lj
    refine ⟨by linarith only [le,lj,dd],?_⟩
    have x:=w.lower
    rw [w.feq] at x ⊢
    exact w.cen.bend w.cp x bn (small.trans (by norm_num)) jh

#print axioms gaussian_calibration
#print axioms Calibrated.normalizations
#print axioms Calibrated.margins
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
