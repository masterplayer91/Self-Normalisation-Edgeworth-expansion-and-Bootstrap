import FaceCauchy

/-! Identifying the iterated labelled contour coefficient with the actual
mixed derivative for a locally analytic shift. Only analyticity on the closed
source budget is used, so a square root need not be holomorphic globally. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Filter Complex Metric
open scoped BigOperators Topology NNReal
open SelfNormalized.ProjectionDisk
variable {k : ℕ}
abbrev PairPlane (k : ℕ) := Plane k × Plane k
abbrev Slot (k : ℕ) := Fin k ⊕ Fin k
def eSlot : Slot k → PairPlane k
  | .inl j => (fun i => if i=j then 1 else 0, 0)
  | .inr j => (0, fun i => if i=j then 1 else 0)

def wordD (F : PairPlane k → ℂ) : List (Slot k) → PairPlane k → ℂ
  | [], x => F x
  | j::w, x => deriv (fun z : ℂ => wordD F w (x + z • eSlot j)) 0

theorem analytic_mixed {F : PairPlane k → ℂ} {x : PairPlane k}
    (hf : AnalyticAt ℂ F x) (w : List (Slot k)) : AnalyticAt ℂ (wordD F w) x := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    let G := wordD F w
    have ha := (((ContinuousLinearMap.apply ℂ ℂ (E:=PairPlane k)) (eSlot j)).analyticAt
      (fderiv ℂ G x)).comp ih.fderiv
    apply ha.congr
    filter_upwards [ih.eventually_analyticAt] with y hy
    have hy' : DifferentiableAt ℂ G (y + (0:ℂ) • eSlot j) := by
      simpa [G] using hy.differentiableAt
    have H := hy'.hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id (0:ℂ)).smul_const (eSlot j)).const_add y)
    simpa [G,wordD,Function.comp_def] using H.deriv.symm

private theorem disk_one {F : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (h : DifferentiableOn ℂ F (closedBall 0 r)) : diskCoeff F r 1 = deriv F 0 := by
  let r' : ℝ≥0 := ⟨r,hr.le⟩
  have h' : DifferentiableOn ℂ F (closedBall 0 r') := h
  exact (h'.hasFPowerSeriesOnBall (R:=r') (by exact_mod_cast hr)).hasFPowerSeriesAt.hasDerivAt.deriv.symm

private theorem disk_congr {F G : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : EqOn F G (sphere 0 r)) : diskCoeff F r 1 = diskCoeff G r 1 := by
  rw [diskCoeff,diskCoeff,cauchyPowerSeries_apply,cauchyPowerSeries_apply]
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz; dsimp only; rw [h hz]

private theorem addLeft (x : PairPlane k) (i : Fin k) (z : ℂ) :
    x + z • eSlot (.inl i) = (addSlot x.1 i z,x.2) := by
  apply Prod.ext
  · funext j; by_cases h : j=i <;> simp [eSlot,addSlot,h,Pi.smul_apply]
  · simp [eSlot]

private theorem addRight (x : PairPlane k) (i : Fin k) (z : ℂ) :
    x + z • eSlot (.inr i) = (x.1,addSlot x.2 i z) := by
  apply Prod.ext
  · simp [eSlot]
  · funext j; by_cases h : j=i <;> simp [eSlot,addSlot,h,Pi.smul_apply]

private theorem bstep (H : ℝ) (hH : 0≤H) (x : PairPlane k) (i : Slot k) (z : ℂ) :
    budget H (x+z • eSlot i).1 (x+z • eSlot i).2 ≤
      budget H x.1 x.2 + (Sum.elim (fun _ => 1) (fun _ => 1+H) i)*‖z‖ := by
  cases i with
  | inl i =>
    rw [addLeft]; dsimp [budget]
    have a := normSum_add x.1 i z
    linarith
  | inr i =>
    rw [addRight]; dsimp [budget]
    have a := mul_le_mul_of_nonneg_left (normSum_add x.2 i z) (by linarith : 0≤1+H)
    linarith

theorem cauchy_word_eq (F : PairPlane k → ℂ) {r H L : ℝ} (hr : 0<r) (hH : 0≤H)
    (hF : ∀ x : PairPlane k, budget H x.1 x.2 ≤ L → AnalyticAt ℂ F x)
    (w : List (Slot k)) (x : PairPlane k)
    (hb : budget H x.1 x.2 + (w.length:ℝ)*r ≤ L) :
    multiCoeff (fun u v => F (u,v)) r H w x.1 x.2 = wordD F w x := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    let b : ℝ := Sum.elim (fun _=>1) (fun _=>1+H) j
    have bp : 0<b := by cases j <;> dsimp [b] <;> linarith
    have rp := div_pos hr bp
    have hstep (z : ℂ) (hz : ‖z‖≤r/b) :
        budget H (x+z • eSlot j).1 (x+z • eSlot j).2 + (w.length:ℝ)*r ≤ L := by
      have bnd := bstep H hH x j z
      change _ ≤ _ + b*‖z‖ at bnd
      have bz := (le_div_iff₀ bp).mp hz
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hb
      nlinarith
    have hd : DifferentiableOn ℂ (fun z : ℂ => wordD F w (x+z • eSlot j))
        (closedBall 0 (r/b)) := by
      intro z hz
      have bs := hstep z (by simpa [Metric.mem_closedBall] using hz)
      have hx := hF (x+z • eSlot j) (by
        exact (le_add_of_nonneg_right (by positivity)).trans bs)
      exact ((analytic_mixed hx w).differentiableAt.comp z
        (((hasDerivAt_id z).smul_const (eSlot j)).const_add x).differentiableAt).differentiableWithinAt
    have he : diskCoeff (fun z : ℂ => multiCoeff (fun u v => F (u,v)) r H w
        (x+z • eSlot j).1 (x+z • eSlot j).2) (r/b) 1 = wordD F (j::w) x := by
      change _ = deriv (fun z : ℂ => wordD F w (x+z • eSlot j)) 0
      rw [← disk_one rp hd]
      apply disk_congr rp.le
      intro z hz
      apply ih
      apply hstep
      simpa [Metric.mem_sphere] using (le_of_eq hz : dist z 0 ≤ r/b)
    cases j with
    | inl i => simpa [b,addLeft,multiCoeff] using he
    | inr i => simpa [b,addRight,multiCoeff] using he

end SelfNormalized.RareGaussian
