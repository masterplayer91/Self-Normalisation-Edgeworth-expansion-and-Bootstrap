import Wild45.Inversion
import Wild45.Ratio
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 480000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem pull {X : Type*} [TopologicalSpace X] (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => f (a x) (b x)) :=
  hf.comp (ha.prodMk hb)
theorem pullW (f : ℝ → ℝ → ℝ) (hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (u t : ℝ) : Continuous (fun w => f (w*u) t) :=
  pull f hc (continuous_id.mul continuous_const) continuous_const
theorem pullInt (m : Weight ν) (f : ℝ → ℝ → ℝ) (hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ w, f (w*p.1) p.2 ∂(ν:Measure ℝ)) :=
  m.expect (f:=fun (p:ℝ × ℝ) w => f (w*p.1) p.2)
    (pull f hc (continuous_snd.mul continuous_fst.fst) continuous_fst.snd)

variable (T : Target)
theorem Hcont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => H T ν p.1 p.2) :=
  (Fcont T).comp (continuous_fst.prodMk (Qcont T m))
theorem Hw (m : Weight ν) (u t : ℝ) : Continuous (fun w => H T ν (w*u) t) :=
  pullW (H T ν) (Hcont T m) u t
theorem Kcont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => K T ν p.1 p.2) :=
  pullInt m (H T ν) (Hcont T m)
theorem Kmono (m : Weight ν) (u : ℝ) : StrictMono (K T ν u) :=
  fun s t h => strict_int (m.int (Hw T m u s)) (m.int (Hw T m u t))
    (fun w => Fmono T (w*u) (Qmono T m (w*u) h))



theorem h4_cont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => h4 T ν p.1 p.2) := by
  have j := (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).prodMk (Qcont T m)
  have d := (dr_cont T).comp ((Qcont T m).prodMk continuous_snd)
  have r := (wm_cont m 4 (quartic_cont T)).comp j
  have l := ((cubic_cont T).comp (Qcont T m)).add (r.mul continuous_fst)
  exact (((quartic_cont T).comp j).sub r).sub (d.mul l)

def k4 (T : Target) (ν : ProbabilityMeasure ℝ) := wm ν 4 (h4 T ν)
theorem k4_cont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => k4 T ν p.1 p.2) :=
  wm_cont m 4 (h4_cont T m)

theorem Kexp (m : Weight ν) (u t : ℝ) : K T ν u t = base T t + k4 T ν u t*u^4 := by
  have i : Continuous (fun w => h4 T ν (w*u) t*w^4) :=
    (pullW _ (h4_cont T m) u t).mul
      (continuous_id.pow _)
  have eq (w : ℝ) : H T ν (w*u) t =
      base T t + linearTerm T t*w*u + h4 T ν (w*u) t*w^4*u^4 := by rw [Hexp T m];ring
  unfold K
  simp_rw [eq]
  rw [integral_add (m.int (f:=fun w => base T t + linearTerm T t*w*u) (by fun_prop))
      ((m.int i).mul_const _),
    integral_add (integrable_const _) (m.int (f:=fun w => linearTerm T t*w*u) (by fun_prop)),
    integral_mul_const,integral_const_mul,m.mean,integral_mul_const]
  simp [wm,k4]
theorem Kzero (m : Weight ν) (t : ℝ) : K T ν 0 t = base T t := by simp [Kexp T m]
theorem k4zero (m : Weight ν) (t : ℝ) :
    k4 T ν 0 t = fourth T (raw ν 4) t * raw ν 4 := by rw [k4,wm_zero,h4_zero T m]

end Wild45
