import SelfNormalized.Section829Levels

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

variable {h:Rows n p→ℝ} {C:ℝ}

def signedMode (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (a:ℝ) (h:Rows n p→ℝ) (s:ℝ):Mode n p:=
  (shiftedMode w χ d₀ (moved a h) s-reference w χ d₀ a) -
    times (fun x=> -h x) (gradientMode w χ d₀ a)

variable (l:AtLevel w χ d₀ η L F a H h)
include l

omit [NeZero n] [NeZero p] in
theorem AtLevel.moving (hs:|s|≤1/(n:ℝ)^2):
    BandMode (shiftedMode w χ d₀ (moved a h) s) 16:=by
  apply l.band _ l.center _ _ hs
  intro x y
  rw [moved,moved,sub_sub_sub_cancel_left,abs_sub_comm]
  exact l.lip x y

omit [NeZero n] [NeZero p] in
theorem AtLevel.negative:Amp (fun x=>-h x) (n:ℝ):=by
  constructor
  · intro x; rw [abs_neg];exact (l.clip x).trans (by linarith only [l.nn,l.eu])
  intro x y
  rw [neg_sub_neg,abs_sub_comm]
  exact (l.lip x y).trans (mul_le_mul_of_nonneg_right l.big (norm_nonneg _))

omit [NeZero n] [NeZero p] in
theorem AtLevel.control (hs:|s|≤1/(n:ℝ)^2):
    BandMode (signedMode w χ d₀ a h s) 22:=
  (((l.moving hs).sub (l.constant l.current) l.nn).increase
    (by linarith only [l.nn]) (by decide:17≤21)).sub
    (l.gradient.times l.negative l.nn) l.nn

omit [NeZero p] in
theorem AtLevel.recover_signed (hs:|s|≤1/(n:ℝ)^2)
    (q:KernelLaw n T w K) (hn:0≤H):
    recover (signedMode w χ d₀ a h s) =
      fun x=>recover (shiftedMode w χ d₀ (moved a h) s) x - faceTrial w χ d₀ a x +
        h x*trialDerivative w χ d₀ a x:=by
  funext x
  rw [signedMode,recover_sub ((l.moving hs).sub (l.constant l.current) l.nn)
    (l.gradient.times l.negative l.nn),recover_sub (l.moving hs) (l.constant l.current),
    recover_times,l.gradient_eq q hn]
  rw [reference,recover_face q hn (l.smooth a l.current),neg_mul,sub_neg_eq_add]

omit [NeZero p] in
theorem AtLevel.base_error (z:NumSpace p) (x:Rows n p):
    ‖signedMode w χ d₀ a h 0 z x‖ ≤
       boxPrice p L*freqWindow z*(h x^2+1/(n:ℝ)*|h x|):=by
  have ln:=zero_le_one.trans l.pos
  have bp:=boxPrice_pos p ln
  have wn:=window_nn z
  have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let d:=fun t=>chartWidth d₀ t (shift d₀ x)
  have eq:signedMode w χ d₀ a h 0 z x=((χ (shift d₀ x):ℂ)*w z)*
      (rectFourier z (d (a-h x))-rectFourier z (d a)+
        (↑(h x/(1/(n:ℝ))):ℂ)*(rectFourier z (d (a+1/n))-rectFourier z (d a))):=by
    simp only [signedMode,Pi.sub_apply,times,gradientMode,reference,shiftedMode,moved,
      add_zero,d,show h x/(1/(n:ℝ))=h x*n by rw [one_div,div_inv_eq_mul],Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  rw [eq,norm_mul]
  by_cases nz:χ (shift d₀ x)=0
  · rw [nz,Complex.ofReal_zero,zero_mul,norm_zero,zero_mul];positivity
  have e:=(l.path x nz).compensated (H:=h x) z ln l.current (l.center x) l.next (by positivity)
  refine (mul_le_of_le_one_left (norm_nonneg _) (l.coef z x)).trans (e.trans_eq ?_)
  unfold freqWindow boxDecay
  ring

#print axioms AtLevel.base_error

end SelfNormalized.TwoRunBounds.Pop
end
