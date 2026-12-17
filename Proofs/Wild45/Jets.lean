import Wild45.Fit0
import Wild45.Secants
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

variable (T : Target)
def linearTerm (T : Target) (t : ℝ) := (tag T - 1)*pdf t
def cubic (T : Target) (t : ℝ) := (1-tag T)*A3 t
def sixth (T : Target) (u t : ℝ) :=
  (1+tag T)*L6 t/2 + curveR t u + tag T*curveR t (-u)
def quartic (T : Target) (u t : ℝ) :=
  (1+tag T)*A4 t + (1-tag T)*A5 t*u + sixth T u t*u^2

attribute [local fun_prop] pdf_cont phi_cont
@[fun_prop] theorem ac3 : Continuous A3 := by unfold A3;fun_prop
@[fun_prop] theorem ac4 : Continuous A4 := by unfold A4;fun_prop
@[fun_prop] theorem ac5 : Continuous A5 := by unfold A5;fun_prop
@[fun_prop] theorem ac6 : Continuous L6 := by unfold L6;fun_prop
@[fun_prop] theorem cubic_cont : Continuous (cubic T) := by unfold cubic;fun_prop
theorem sixth_cont : Continuous (fun p : ℝ × ℝ => sixth T p.1 p.2) := by
  have l := curveR_cont.comp (continuous_snd.prodMk (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))
  have r := curveR_cont.comp (continuous_snd.prodMk (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).neg)
  exact Continuous.add (Continuous.add (by fun_prop) l) (continuous_const.mul r)
theorem quartic_cont : Continuous (fun p : ℝ × ℝ => quartic T p.1 p.2) :=
  Continuous.add (by fun_prop) ((sixth_cont T).mul (continuous_fst.pow 2))

theorem Fexp (u t : ℝ) : F T u t =
    base T t + linearTerm T t*u + cubic T t*u^3 + quartic T u t*u^4 := by
  have a := curve t u
  have b := curve t (-u)
  rw [neg_sq, sub_neg_eq_add] at b
  unfold F base linearTerm cubic quartic sixth
  rw [a,b]
  ring

def wm (ν : ProbabilityMeasure ℝ) (k : ℕ) (f : ℝ → ℝ → ℝ) (u t : ℝ) :=
  ∫ w, f (w*u) t * w^k ∂(ν:Measure ℝ)

theorem wm_cont (m : Weight ν) (k : ℕ) {f : ℝ → ℝ → ℝ}
    (c : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => wm ν k f p.1 p.2) :=
  m.expect (f:=fun (p:ℝ × ℝ) w => f (w*p.1) p.2*w^k)
    ((c.comp ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)).mul
      (continuous_snd.pow _))

theorem wm_zero (ν : ProbabilityMeasure ℝ) (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    wm ν k f 0 t = f 0 t * raw ν k := by simp [wm,raw,integral_const_mul]

theorem Cexp (m : Weight ν) (u t : ℝ) :
    C T ν u t = base T t + cubic T t*u^3 + wm ν 4 (quartic T) u t*u^4 := by
  have i : Continuous (fun w => quartic T (w*u) t*w^4) :=
    ((quartic_cont T).comp ((continuous_id.mul continuous_const).prodMk continuous_const)).mul
      (continuous_id.pow _)
  have j : Continuous (fun w : ℝ => base T t + linearTerm T t*w*u + cubic T t*w^3*u^3) := by fun_prop
  have eq (w : ℝ) : F T (w*u) t = base T t + linearTerm T t*w*u +
      cubic T t*w^3*u^3 + quartic T (w*u) t*w^4*u^4 := by rw [Fexp];ring
  unfold C
  simp_rw [eq]
  rw [integral_add (m.int j) ((m.int i).mul_const _),
    integral_add (m.int (f:=fun w => base T t + linearTerm T t*w*u) (by fun_prop))
      (m.int (f:=fun w => cubic T t*w^3*u^3) (by fun_prop)),
    integral_add (integrable_const _) (m.int (f:=fun w => linearTerm T t*w*u) (by fun_prop))]
  have e := m.cube
  unfold raw at e
  rw [integral_mul_const,integral_const_mul,m.mean,integral_mul_const,integral_const_mul,e,
    integral_mul_const]
  simp [wm]

end Wild45
