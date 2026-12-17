import SelfNormalized.Section829Field

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {h:Rows n p→ℝ}

/-- Common chart and data-dependent displacement at one central level. -/
structure AtLevel (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (η L F a H:ℝ) (h:Rows n p→ℝ):Prop extends Field w χ d₀ η L F where
  big : F≤(n:ℝ)
  eu : η<1/2
  level : a∈Icc η (1-η)
  short : 1/(n:ℝ)≤η/2
  clip : ∀x,|h x|≤η/8
  size : ∀x,|h x|≤F*√(sixthWidth x)
  approx : ∀x,|h x-globalMark w χ d₀ a x|≤F*sixthWidth x
  lip : ∀x y,|h x-h y|≤F*‖nonlin x-nonlin y‖
  smooth : ∀t∈Icc (η/2) (1-η/2),
    SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))

def moved (a:ℝ) (h:Rows n p→ℝ):Rows n p→ℝ:=fun x=>a-h x
def reference (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (t:ℝ):Mode n p:=
  shiftedMode w χ d₀ (fun _=>t) 0
def gradientMode (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ):Mode n p:=
  times (fun _=>(n:ℝ)) (reference w χ d₀ (a+1/n)-reference w χ d₀ a)

variable (l:AtLevel w χ d₀ η L F a H h)
include l
omit [NeZero n] [NeZero p] in
theorem AtLevel.central (x:Rows n p):moved a h x∈Icc (3*η/4) (1-3*η/4):=by
  unfold moved;constructor <;> linarith only [l.level.1,l.level.2,l.ep,
    (abs_le.mp (l.clip x)).1,(abs_le.mp (l.clip x)).2]

omit [NeZero n] [NeZero p] in
theorem AtLevel.admissible (x:Rows n p) (hs:|s|≤η/4):
    moved a h x+s∈Icc (η/2) (1-η/2):=by
  obtain ⟨u,v⟩:=l.central x
  constructor <;>linarith only [u,v,(abs_le.mp hs).1,(abs_le.mp hs).2]

omit [NeZero n] [NeZero p] in
theorem AtLevel.center (x:Rows n p):moved a h x∈Icc (η/2) (1-η/2):=by
  constructor <;>linarith only [(l.central x).1,(l.central x).2,l.ep]

omit [NeZero n] [NeZero p] in
theorem AtLevel.current:a∈Icc (η/2) (1-η/2):=by
  constructor <;>linarith only [l.level.1,l.level.2,l.ep]
omit [NeZero n] [NeZero p] in
theorem AtLevel.next:a+1/(n:ℝ)∈Icc (η/2) (1-η/2):=by
  constructor <;>linarith only [l.level.1,l.level.2,l.ep,l.short,show 0≤1/(n:ℝ) by positivity]

omit [NeZero n] [NeZero p] in
theorem AtLevel.cm:Measurable h:=
  Amp.meas (L:=n) ⟨fun x=>(l.clip x).trans (by linarith [l.nn,l.eu]),fun x y=>
    (l.lip x y).trans (mul_le_mul_of_nonneg_right l.big (norm_nonneg _))⟩ (by positivity)

omit [NeZero n] [NeZero p] in
theorem AtLevel.constant (ht:t∈Icc (η/2) (1-η/2)):
    BandMode (reference w χ d₀ t) 16:=
  l.band _ (fun _=>ht) (fun x y=>by rw [sub_self,abs_zero];exact mul_nonneg l.fp (norm_nonneg _))
    0 (by rw [abs_zero];positivity)

omit [NeZero n] [NeZero p] in
theorem AtLevel.gradient:BandMode (gradientMode w χ d₀ a) 19:=
  ((l.constant l.next).sub (l.constant l.current) l.nn).times
    ⟨fun x=>by rw [abs_of_nonneg (Nat.cast_nonneg _)],fun x y=>by
      rw [sub_self,abs_zero];positivity⟩ l.nn

omit [NeZero p] in
theorem AtLevel.gradient_eq (q:KernelLaw n T w K) (hn:0≤H):
    recover (gradientMode w χ d₀ a)=trialDerivative w χ d₀ a:=by
  funext x
  rw [gradientMode,recover_times,recover_sub (l.constant l.next) (l.constant l.current)]
  unfold reference
  rw [recover_face q hn (l.smooth _ l.next),recover_face q hn (l.smooth _ l.current)]
  rfl
omit [NeZero n] [NeZero p] in
theorem AtLevel.change (hr:|r|≤η/4) (hs:|s|≤1/(n:ℝ)^2):
    BandMode (shiftedMode w χ d₀ (fun x=>moved a h x+r) s) 16:=by
  apply l.band _ (fun x=>l.admissible x hr) _ _ hs
  intro x y
  rw [add_sub_add_right_eq_sub,moved,moved,sub_sub_sub_cancel_left,abs_sub_comm]
  exact l.lip x y

#print axioms AtLevel.gradient_eq

end SelfNormalized.TwoRunBounds.Pop
end
