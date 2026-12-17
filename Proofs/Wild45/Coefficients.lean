import Wild45.Levels
import Wild45.Match
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Coefficients in the one-spike calculation. Their non-vanishing is
separate from identifying them as derivatives of the limiting experiment. -/
def A3 (t : ℝ) := (2*t^2+1)*pdf t/6
def A4 (t : ℝ) := t*(t^2-3)*pdf t/12
def L6 (t : ℝ) := -t*(2*t^4-5*t^2-15)*pdf t/45
def fourth (T : Target) (r t : ℝ) :=
  match T with
  | .upper => (1-r)*A4 t - t*A3 t
  | .absolute => 2*(1-r)*A4 t

def factor4 (T : Target) (r t : ℝ) :=
  match T with
  | .upper => (3*r-5) - (r+3)*t^2
  | .absolute => 2*(1-r)*(t^2-3)

theorem fourth_factor (T : Target) (r t : ℝ) :
    fourth T r t = t * pdf t * factor4 T r t / 12 := by
  cases T <;> simp only [fourth,A4,A3,factor4] <;> ring

theorem unique_fourth (T : Target) (hr : 2 ≤ r) {s t : ℝ} (sp : 0 < s) (tp : 0 < t)
    (hs : fourth T r s = 0) (ht : fourth T r t = 0) : s = t := by
  have elim (u : ℝ) (up : 0 < u) (hu : fourth T r u = 0) : factor4 T r u = 0 := by
    rw [fourth_factor] at hu
    have h : u*pdf u*factor4 T r u = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left (mul_pos up (pos_pdf u)).ne'
  have h := elim s sp hs
  have k := elim t tp ht
  have eq : s^2 - t^2 = 0 := by
    cases T <;> simp only [factor4] at h k
    · have e : (r+3)*(s^2-t^2) = 0 := by linarith
      exact (mul_eq_zero.mp e).resolve_left (by linarith)
    · have e : (1-r)*(s^2-t^2) = 0 := by linarith
      exact (mul_eq_zero.mp e).resolve_left (by linarith)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((sq_sub_sq s t).symm.trans eq)).resolve_left
    (add_pos sp tp).ne')

theorem unique_sixth {s t : ℝ} (sp : 0 < s) (tp : 0 < t)
    (hs : L6 s = 0) (ht : L6 t = 0) : s = t := by
  have elim (u : ℝ) (up : 0 < u) (hu : L6 u = 0) :
      2*u^4-5*u^2-15 = 0 := by
    unfold L6 at hu
    have h : -u*(2*u^4-5*u^2-15)*pdf u = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pos_pdf u).ne')).resolve_left
      (neg_ne_zero.mpr up.ne')
  have h := elim s sp hs
  have k := elim t tp ht
  have eq : (s^2-t^2)*(2*s^2*t^2+15) = 0 := by
    linear_combination t^2*h - s^2*k
  have e := (mul_eq_zero.mp eq).resolve_right (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((sq_sub_sq s t).symm.trans e)).resolve_left
    (add_pos sp tp).ne')

def side : Rule → Target
  | .single T _ | .doubleFit T _ => T
  | .twoRun .. => .absolute

def degree : Rule → ℕ
  | .twoRun .. => 6
  | _ => 4

def leading (R : Rule) (t : ℝ) : ℝ :=
  match R with
  | .single T ν => fourth T (raw ν 4) t
  | .doubleFit T ν => (1 - raw ν 4)*fourth T (raw ν 4) t
  | .twoRun ν₁ ν₂ => (1 - combine (raw ν₁ 6) (raw ν₂ 6))*L6 t

/-- Only the multiplier information used in the algebraic step. -/
def MomentData : Rule → Prop
  | .single _ ν | .doubleFit _ ν => Match ν
  | .twoRun ν₁ ν₂ => raw ν₁ 4 = 3 ∧ raw ν₂ 4 = 21/5 ∧
      raw ν₁ 6 = 15 ∧ raw ν₂ 6 = 223/7

theorem interior_coefficient (ep : 0 < η) (eu : η < 1/2) {R : Rule}
    (h : MomentData R) : ∃ t : ℝ, 0 < t ∧ level (side R) t ∈ Set.Ioo η (1-η) ∧
    leading R t ≠ 0 := by
  apply choose_level ep eu
  intro s t sp tp hs ht
  cases R with
  | single T ν => exact unique_fourth T (fourth_ge h) sp tp hs ht
  | doubleFit T ν =>
    have r2 := fourth_ge (ν:=ν) h
    have nz : 1 - raw ν 4 ≠ 0 := by linarith
    simp only [leading, mul_eq_zero, nz, false_or] at hs ht
    exact unique_fourth T r2 sp tp hs ht
  | twoRun ν₁ ν₂ =>
    obtain ⟨_,_,e,f⟩ := h
    simp only [leading,e,f,two_run_moments.2.2,mul_eq_zero,
      show (296:ℝ)/21 ≠ 0 by norm_num,false_or] at hs ht
    exact unique_sixth sp tp hs ht

end Wild45
#print axioms Wild45.interior_coefficient
