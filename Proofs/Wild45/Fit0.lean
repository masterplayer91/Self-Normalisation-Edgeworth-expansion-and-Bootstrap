import Wild45.Curve
import Wild45.Weights
import Wild45.Reference
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/- A monotone extension for negative absolute thresholds. We only invert it
at positive nominal probabilities. -/
def tag : Target → ℝ
  | .upper => 0
  | .absolute => 1
def base (T : Target) (t : ℝ) := Φ t + tag T*(Φ t-1)
def F (T : Target) (u t : ℝ) :=
  Φ (t*√(1+u^2)-u) + tag T*(Φ (t*√(1+u^2)+u)-1)
def C (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  ∫ w, F T (w*u) t ∂(ν : Measure ℝ)
def Q (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  sInf {y | base T t ≤ C T ν u y}
def H (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  F T u (Q T ν u t)
def K (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  ∫ w, H T ν (w*u) t ∂(ν : Measure ℝ)

variable (T : Target)
theorem tag_nn : 0 ≤ tag T := by cases T <;> simp [tag]
theorem base_level (tp : 0 < t) : base T t = level T t := by
  cases T <;> simp [base,tag,level,absolute_level tp.le] <;> ring
@[fun_prop] theorem base_cont : Continuous (base T) := by
  have := phi_cont
  unfold base; fun_prop
theorem base_mono : StrictMono (base T) :=
  fun _ _ l => add_lt_add_of_lt_of_le (normal_strict l)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (normal_strict l).le 1) (tag_nn T))
@[fun_prop] theorem Fcont :
    Continuous (fun p : ℝ × ℝ => F T p.1 p.2) := by
  have := phi_cont
  unfold F; fun_prop
theorem Fmono (u : ℝ) : StrictMono (F T u) := by
  intro s t hs
  have e := mul_lt_mul_of_pos_right hs (by positivity : 0 < √(1+u^2))
  exact add_lt_add_of_lt_of_le (normal_strict (by linarith : s*√(1+u^2)-u < t*√(1+u^2)-u))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (normal_strict
      (by linarith : s*√(1+u^2)+u < t*√(1+u^2)+u)).le 1) (tag_nn T))

theorem Fzero (t : ℝ) : F T 0 t = base T t := by simp [F,base]
theorem Czero (ν : ProbabilityMeasure ℝ) (t : ℝ) : C T ν 0 t = base T t := by
  simp [C,Fzero]

theorem strict_int {f g : ℝ → ℝ} (fi : Integrable f (ν:Measure ℝ))
    (gi : Integrable g (ν:Measure ℝ)) (e : ∀ x, f x < g x) :
    (∫ w,f w ∂(ν:Measure ℝ)) < ∫ w,g w ∂(ν:Measure ℝ) := by
  have h : f ≤ g := fun x => (e x).le
  apply lt_of_le_of_ne (integral_mono fi gi h)
  intro q
  obtain ⟨x,hx⟩ := ((integral_eq_iff_of_ae_le fi gi (ae_of_all _ h)).mp q).exists
  exact (e x).ne hx

theorem Fw (u t : ℝ) : Continuous (fun w => F T (w*u) t) :=
  (Fcont T).comp ((continuous_id.mul continuous_const).prodMk continuous_const)
theorem Ccont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => C T ν p.1 p.2) :=
  m.expect (f:=fun (p:ℝ × ℝ) w => F T (w*p.1) p.2)
    ((Fcont T).comp ((continuous_snd.mul (continuous_fst.fst)).prodMk continuous_fst.snd))
theorem Cmono (m : Weight ν) (u : ℝ) : StrictMono (C T ν u) :=
  fun s t h => strict_int (m.int (Fw T u s)) (m.int (Fw T u t)) (fun _ => Fmono T _ h)

theorem solve {g : ℝ → ℝ} (mono : StrictMono g) (ht : g t = a) :
    sInf {s | a ≤ g s} = t := by
  exact IsLeast.csInf_eq ⟨ht.ge,fun y h => mono.le_iff_le.mp (ht.trans_le h)⟩

theorem Freach (u t : ℝ) :
    base T t < F T u (|t|+2) ∧ F T u (-(|t|+2)) < base T t := by
  have l : |u| ≤ √(1+u^2) := Real.le_sqrt_of_sq_le (by rw [sq_abs];linarith)
  have r : 1 ≤ √(1+u^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have s := mul_le_mul_of_nonneg_left r (abs_nonneg t)
  have ⟨l₁,l₂⟩ := abs_le.mp l
  have h := le_abs_self t
  have k := neg_le_abs t
  unfold base F
  constructor <;> apply add_lt_add_of_lt_of_le
  · apply normal_strict;linarith
  · apply mul_le_mul_of_nonneg_left _ (tag_nn T)
    exact sub_le_sub_right (normal_strict (show t < (|t|+2)*√(1+u^2)+u by linarith)).le 1
  · apply normal_strict;linarith
  · apply mul_le_mul_of_nonneg_left _ (tag_nn T)
    exact sub_le_sub_right (normal_strict (show -(|t|+2)*√(1+u^2)+u < t by linarith)).le 1

theorem C_Q (m : Weight ν) (u t : ℝ) : C T ν u (Q T ν u t) = base T t := by
  have l := strict_int (ν:=ν) (m.int (Fw T u (-(|t|+2)))) (integrable_const (base T t))
    (fun w => (Freach T (w*u) t).2)
  have r := strict_int (ν:=ν) (integrable_const (base T t)) (m.int (Fw T u (|t|+2)))
    (fun w => (Freach T (w*u) t).1)
  have c : Continuous (C T ν u) := (Ccont T m).comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show -(|t|+2) ≤ |t|+2 by linarith [abs_nonneg t])
    c.continuousOn (show base T t ∈ Set.Icc (C T ν u (-(|t|+2))) (C T ν u (|t|+2)) from
      ⟨by simpa [C] using l.le,by simpa [C] using r.le⟩)
  unfold Q
  rw [solve (Cmono T m u) hy]
  exact hy

theorem Qzero (m : Weight ν) (t : ℝ) : Q T ν 0 t = t :=
  (Cmono T m 0).injective ((C_Q T m 0 t).trans (Czero T _ _).symm)

theorem Qmono (m : Weight ν) (u : ℝ) : StrictMono (Q T ν u) := by
  intro s t h
  apply (Cmono T m u).lt_iff_lt.mp
  rw [C_Q T m, C_Q T m]
  exact base_mono T h


end Wild45
