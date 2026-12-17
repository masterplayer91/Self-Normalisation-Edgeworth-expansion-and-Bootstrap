import SelfNormalized.Section829Recover
import SelfNormalized.Section829BoxChart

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

/-- Local information for the smooth boxes, uniform over all rows and levels. -/
structure Field (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (η L F:ℝ):Prop where
  pos : 1≤L
  fp : 0≤F
  nn : 2≤(n:ℝ)
  ep : 0<η
  coef : ∀z x,‖(χ (shift d₀ x):ℂ)*w z‖≤1
  path : ∀x,χ (shift d₀ x)≠0 →
    WidthPath (fun a=>chartWidth d₀ a (shift d₀ x)) (η/2) (1-η/2) L
  min : ∀x,χ (shift d₀ x)≠0 → ∀t∈Icc (η/2) (1-η/2),∀j,
    1/(n:ℝ)^2≤chartWidth d₀ t (shift d₀ x) j
  band : ∀v:Rows n p→ℝ, (∀x,v x∈Icc (η/2) (1-η/2)) →
    (∀x y,|v x-v y|≤F*‖nonlin x-nonlin y‖) →
    ∀s,|s|≤1/(n:ℝ)^2 → BandMode (shiftedMode w χ d₀ v s) 16

variable {f g:Rows n p→ℝ}
omit [NeZero p] [NeZero n] in
theorem Field.range (h:Field w χ d₀ η L F) (x:Rows n p) (nz:χ (shift d₀ x)≠0)
    (ha:a∈Icc (η/2) (1-η/2)) (hs:|s|≤1/(n:ℝ)^2) (j:degreeSlots p 1):
    chartWidth d₀ a (shift d₀ x) j+s∈Icc 0 (L+1):=by
  have u:1/(n:ℝ)^2≤1:=by rw [div_le_iff₀ (by have:=h.nn;positivity:0<(n:ℝ)^2)];nlinarith [h.nn]
  have p:=(h.path x nz).range a ha j
  obtain ⟨b,c⟩:=abs_le.mp hs
  constructor <;>linarith only [b,c,h.min x nz a ha j,p.2,u]

omit [NeZero p] [NeZero n] in
theorem Field.pair (h:Field w χ d₀ η L F) (x:Rows n p) (z:NumSpace p)
    (ha:f x∈Icc (η/2) (1-η/2)) (hb:g x∈Icc (η/2) (1-η/2))
    (hs:|s|≤1/(n:ℝ)^2) (ht:|t|≤1/(n:ℝ)^2) (rn:0≤r)
    (ab:|f x-g x|≤r) (st:|s-t|≤r):
    ‖shiftedMode w χ d₀ f s z x-shiftedMode w χ d₀ g t z x‖≤
       boxPrice p (L+1)*freqWindow z*r:=by
  have ln:0≤L:=zero_le_one.trans h.pos
  have bp:=boxPrice_pos p (by positivity:0≤L+1)
  have wn:=window_nn z
  by_cases nz:χ (shift d₀ x)=0
  · simp only [shiftedMode,nz,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero];positivity
  have pr:=(h.path x nz).lip ha hb
  have d(j:degreeSlots p 1):|chartWidth d₀ (f x) (shift d₀ x) j+s-
      (chartWidth d₀ (g x) (shift d₀ x) j+t)|≤(L+1)*r:=by
    rw [add_sub_add_comm,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((pr j).trans (mul_le_mul_of_nonneg_left ab ln)) st)
  rw [shiftedMode,shiftedMode,←mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (h.coef z x)).trans ?_
  refine (rect_diff z (by positivity:0≤L+1) (h.range x nz ha hs)
    (h.range x nz hb ht) rn d).trans ?_
  have dec:=boxDecay_pos z
  have q:1+‖z‖≤(1+‖z‖)^2:=by nlinarith [norm_nonneg z]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q (mul_pos bp dec).le) rn).trans_eq ?_
  unfold boxDecay freqWindow;ring

def boxSum (p:ℕ) (L:ℝ):=1+boxPrice p L+boxPrice p (L+1)
theorem boxSum_one (p:ℕ) (ln:0≤L):1≤boxSum p L:=by
  unfold boxSum;linarith [boxPrice_pos p ln,boxPrice_pos p (by positivity:0≤L+1)]

#print axioms Field.pair

end SelfNormalized.TwoRunBounds.Pop
end
