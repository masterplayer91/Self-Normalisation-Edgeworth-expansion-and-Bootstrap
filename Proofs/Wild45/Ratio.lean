import Wild45.Jets
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

def density (T : Target) (t : ℝ) := (1+tag T)*pdf t
def ratio (T : Target) (f g : ℝ → ℝ) (y t : ℝ) :=
  dd f g y t / dd (base T) (density T) y t

variable (T : Target)
theorem pos_density (t : ℝ) : 0 < density T t :=
  mul_pos (by linarith [tag_nn T]) (pos_pdf t)
theorem base_diff (t : ℝ) : HasDerivAt (base T) (density T t) t := by
  convert (cdf_derivative t).add (((cdf_derivative t).sub_const 1).const_mul (tag T)) using 1
  unfold density;ring
theorem r_cont {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => ratio T f g p.1 p.2) :=
  (dd_cont df cg).div (dd_cont (base_diff T) (continuous_const.mul pdf_cont))
    (fun p => dd_ne (base_mono T) (pos_density T) _ _)

theorem ratio_eq (f g : ℝ → ℝ) (y t : ℝ) :
    f y - f t = ratio T f g y t * (base T y-base T t) := by
  rw [dd_eq f g y t, dd_eq (base T) (density T) y t, ratio,
    ←mul_assoc, div_mul_cancel₀ _ (dd_ne (base_mono T) (pos_density T) y t)]

def dl (T : Target) (t : ℝ) := (tag T-1)*(-t*pdf t)
def dr (T : Target) := ratio T (linearTerm T) (dl T)
theorem dr_cont : Continuous (fun p : ℝ × ℝ => dr T p.1 p.2) :=
  r_cont T (fun t => (pdf_derivative t).const_mul _) (by
    have := pdf_cont
    unfold dl;fun_prop)
theorem dr_self (t : ℝ) :
    dr T t t = match T with | .upper => t | .absolute => 0 := by
  cases T <;> simp [dr,ratio,dd,dl,density,tag] <;> field_simp [(pos_pdf t).ne']

def lift3 (T : Target) (ν : ProbabilityMeasure ℝ) (u y : ℝ) :=
  cubic T y + wm ν 4 (quartic T) u y*u
def h4 (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  let y := Q T ν u t
  quartic T u y - wm ν 4 (quartic T) u y - dr T y t * lift3 T ν u y

theorem baseQ (m : Weight ν) (u t : ℝ) :
    base T (Q T ν u t) - base T t =
      -(lift3 T ν u (Q T ν u t))*u^3 := by
  have e := C_Q T m u t
  rw [Cexp T m] at e
  unfold lift3
  linear_combination e

theorem Hexp (m : Weight ν) (u t : ℝ) :
    H T ν u t = base T t + linearTerm T t * u + h4 T ν u t * u^4 := by
  have e := ratio_eq T (linearTerm T) (dl T) (Q T ν u t) t
  rw [baseQ T m] at e
  unfold H
  rw [Fexp]
  simp only [h4,dr,lift3] at *
  have d := baseQ T m u t
  unfold lift3 at d
  linear_combination d + u * e

theorem h4_zero (m : Weight ν) (t : ℝ) : h4 T ν 0 t = fourth T (raw ν 4) t := by
  simp only [h4,Qzero T m,lift3,dr_self,wm_zero]
  cases T <;> simp [quartic,cubic,tag,fourth] <;> ring

end Wild45
