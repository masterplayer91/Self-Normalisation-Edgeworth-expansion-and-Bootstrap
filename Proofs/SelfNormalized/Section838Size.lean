import SelfNormalized.Section838Mean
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
def shiftCost (κ U η c:ℝ):=c*coeffCost κ U η 2
def stretch (κ U η c:ℝ):=1+shiftCost κ U η c
def rootCost (M κ U η c:ℝ):=movement M κ U η (shiftCost κ U η c)
def slopeCost (κ U η c:ℝ) := c*normCost κ U η
def largeCost (κ U η c:ℝ) := slopeCost κ U η c*stretch κ U η c

theorem radius_one (kp:0<κ) (cn:0≤c) : 1≤stretch κ U η c :=
  le_add_of_nonneg_right (mul_nonneg cn (cost_nonneg kp _ _ _))

variable [NeZero p] {f:ℝ} (h:Central P F M κ U η (height η p) s)
    (cp:0<c) (low:√(logSize 1 p)/c ≤ f)
include h cp low
theorem Central.coeffs (n:ℕ):
    mass (linearArray n P F s f⁻¹) ≤ shiftCost κ U η c*√(logSize 1 p) := by
  have lp:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  have rp:=sqrt_pos.mpr lp
  have fp:0<f:=(div_pos rp cp).trans_le low
  have b:f⁻¹*√(logSize 1 p)≤c:=by
    rw [inv_mul_eq_div,div_le_iff₀ fp,mul_comm]
    exact (div_le_iff₀ cp).mp low
  refine (h.linear n f⁻¹).trans ?_
  rw [abs_of_pos (inv_pos.mpr fp)]
  have w:=mul_le_mul_of_nonneg_right b (mul_nonneg (cost_nonneg h.kp U η 2) rp.le)
  calc
    _ = (f⁻¹*√(logSize 1 p))*(coeffCost κ U η 2*√(logSize 1 p)):=by
      rw [show ∀x y z:ℝ,(x*z)*(y*z)=x*(y*z^2) from fun _ _ _=>by ring,sq_sqrt lp.le]
    _ ≤ _ := w.trans_eq (by unfold shiftCost;ring)

theorem Central.level_rate (mn:0≤M) (n:ℕ):
    |calibrationLevel n P F s f⁻¹-gaussianMaxCDF F s| ≤
      rootCost M κ U η c * ((√(logSize 1 p))^3/√(n:ℝ)) :=
  h.level mn n (mul_nonneg cp.le (cost_nonneg h.kp U η 2)) (h.coeffs cp low n)

theorem Central.scales (n:ℕ) [NeZero n] :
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
      responseScale n P F s r₁*r₁/f ≤ largeCost κ U η c*√D₁:=by
  intro r D R r₁ D₁
  have ro:1≤r:=logSize_ge_one _ _
  have rp:0<r:=zero_lt_one.trans_le ro
  have l:1≤√r:=by simpa using sqrt_le_sqrt ro
  have t:0<√r:=sqrt_pos.mpr rp
  have fp:0<f:=(div_pos t cp).trans_le low
  have rd:r≤D:=by unfold r D logSize;rw [Nat.cast_one,log_one];linarith only [Real.log_natCast_nonneg n]
  have Ro:1≤R:=radius_one h.kp cp.le
  have Rn:0≤R:=zero_le_one.trans Ro
  have rr:r≤r₁:=le_mul_of_one_le_left rp.le (by nlinarith : 1≤R^2)
  have dd:r₁≤D₁:=mul_le_mul_of_nonneg_left rd (sq_nonneg R)
  have eq:√r₁=R*√r:=by rw [show r₁=R^2*r from rfl,sqrt_mul (sq_nonneg _),sqrt_sq Rn]
  have x:=h.scale n (le_refl (logSize 1 p))
  have y:=h.scale n rr
  have pos:=norm_positive h.kp U η
  have a:f⁻¹*√r ≤ c:=by
    rw [inv_mul_eq_div,div_le_iff₀ fp,mul_comm]
    exact (div_le_iff₀ cp).mp low
  refine ⟨fp,rp,rd,rp.trans_le rr,dd,(ro.trans rr).trans dd,?_,?_,x,y,?_,?_⟩
  · have fa:0≤factor η:=zero_le_one.trans (fac_one _)
    have s₀ : |s| ≤ factor η*√r:=h.sq
    rw [add_mul,one_mul]
    exact add_le_add (l.trans (sqrt_le_sqrt (rr.trans dd))) (s₀.trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (rr.trans dd)) fa))
  · rw [eq]
    exact (h.coeffs cp low n).trans (mul_le_mul_of_nonneg_right
      (show shiftCost κ U η c ≤ R by unfold R stretch;linarith) t.le)
  · have b:=mul_le_mul a x (responseScale_pos ..).le cp.le
    have c₀:(f⁻¹*responseScale n P F s r)*√r ≤ slopeCost κ U η c:=by
      rw [mul_right_comm];exact b
    have z:=pow_le_pow_left₀ (mul_nonneg (mul_nonneg (inv_pos.mpr fp).le
      (responseScale_pos ..).le) t.le) c₀ 2
    rwa [mul_pow,sq_sqrt rp.le] at z
  · have b:=mul_le_mul a y (responseScale_pos ..).le cp.le
    have v:=mul_le_mul_of_nonneg_right b (mul_nonneg Rn (sqrt_nonneg r₁))
    have e:responseScale n P F s r₁*r₁/f =
        (f⁻¹*√r*responseScale n P F s r₁)*(R*√r₁):=by
      rw [eq,show r₁=R^2*r from rfl,div_eq_inv_mul]
      conv_rhs => rw [show ∀a b x y:ℝ,a*x*b*(y*(y*x))=a*(b*(y^2*x^2)) from fun _ _ _ _=>by ring,sq_sqrt rp.le]
    rw [e]
    refine v.trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt dd) (mul_nonneg (mul_nonneg cp.le pos.le) Rn)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
