import SelfNormalized.Section829Ops
import SelfNormalized.Section829BoxMode
import SelfNormalized.Section828Rate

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

variable {g f:Mode n p} {j:ℕ} {v:Rows n p→ℝ}
omit [NeZero n] [NeZero p] in
theorem recover_sub (h:BandMode g i) (d:BandMode f j) (x:Rows n p):
    recover (g-f) x=recover g x-recover f x:=by
  simp only [recover,Pi.sub_apply,mul_sub,integral_sub (h.freq x) (d.freq x),Complex.sub_re]

omit [NeZero n] [NeZero p] in
theorem recover_times (h:Rows n p→ℝ) (g:Mode n p) (x:Rows n p):
    recover (times h g) x=h x*recover g x:=by
  unfold recover times
  simp only [mul_left_comm (rawWave _ _) (↑(h x):ℂ),integral_const_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

omit [NeZero n] [NeZero p] in
theorem rawWave_eq (z:NumSpace p) (x:Rows n p):
    rawWave z x=numWave z (point x).1:=by
  have e:=plane_pair x (z,0)
  simp only [planePair,Pi.zero_apply,zero_mul,Finset.sum_const_zero,quad,
    zero_div,add_zero] at e
  rw [rawWave,numWave,e]

omit [NeZero n] [NeZero p] in
theorem recover_shift (q:KernelLaw n T w K) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (v:Rows n p→ℝ) (s:ℝ) (x:Rows n p):
    recover (shiftedMode w χ d₀ v s) x=
      trial (center d₀) (boxProfile w χ (fun t j=>chartWidth d₀ (v x) t j+s)) x:=by
  unfold recover trial bandTrial
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [rawWave_eq,shiftedMode,mul_comm]
  split
  · simp only [center,Prod.fst_add,Prod.snd_add,add_zero,shift,sub_eq_add_neg,
      boxProfile,numWave]
  rename_i h
  simp [q.cut z (le_of_not_ge h)]

omit [NeZero n] [NeZero p] in
theorem recover_inside (q:KernelLaw n T w K) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (v:Rows n p→ℝ):
    recover (shiftedMode w χ d₀ v (-(1/(n:ℝ)^2)))=inside w χ d₀ v:=by
  funext x
  rw [recover_shift q,inside,lower]
  unfold inset
  simp only [sub_eq_add_neg]

omit [NeZero n] [NeZero p] in
theorem recover_outside (q:KernelLaw n T w K) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (v:Rows n p→ℝ):
    recover (shiftedMode w χ d₀ v (1/(n:ℝ)^2))=outside w χ d₀ v:=by
  funext x
  rw [recover_shift q];rfl

omit [NeZero p] in
theorem recover_face (q:KernelLaw n T w K) (hn:0≤H)
    (sm:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))):
    recover (shiftedMode w χ d₀ (fun _=>a) 0)=faceTrial w χ d₀ a:=by
  funext x
  rw [recover_shift q,face_eq hn sm]
  simp only [add_zero]

#print axioms recover_face

end SelfNormalized.TwoRunBounds.Pop
end
