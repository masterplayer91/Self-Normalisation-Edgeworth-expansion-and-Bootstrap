import SelfNormalized.Section827PopTranslate
import SelfNormalized.Section826TailMatrix
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] {H:ℝ} {k:ℕ}

def trial (y:RankPlane p) (f:RankPlane p→ℂ) (x:Rows n p):ℝ:=
  (bandTrial 4 n f (point x+y)).re

def prediction (P:RowLaw p) (n:ℕ) (y:RankPlane p) (f:RankPlane p→ℂ):ℝ:=
  (∫z,translate y (scatterWeight 4 n f) z*approx P n z).re

def TrialControl (P:RowLaw p) (n k:ℕ) (C H:ℝ):Prop:=
  ∀ (y:RankPlane p) (f:RankPlane p→ℂ), SmoothBand 4 k n H f →
    Integrable (trial y f) (sample P n) ∧
    |(∫x,trial y f x ∂sample P n)-prediction P n y f|≤C/(n:ℝ)^2

/-- Uniform over the profile and the deterministic scatter origin.
The constant does not depend on the location of the origin. -/
theorem uniform_trial (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (hn:0≤H) (k:ℕ):
    ∃ C:ℝ, 0<C ∧ ∀n:ℕ, ∀ [NeZero n], TrialControl P n k C H:=by
  have ap:=damping_pos bp ru
  obtain ⟨U,up,wt⟩:=spectral_of_smoothBand p ap hn 4 k
  let C:=bill P (damping b ρ)*(U*(expCost (damping b ρ) (4 * firstOrder p k)+1))
  have cn:0≤C:=by
    have e:=expCost_pos ap (4 * firstOrder p k)
    have g:=bill_nn P (damping b ρ)
    unfold C;positivity
  refine ⟨C+1,by positivity,?_⟩
  intro n _ y f h
  obtain ⟨i,_,bd⟩:=synthesis_error std hm gap bp ru ap le_rfl up.le (wt n f h) y
  simp_rw [smoothBand_synthesis hn h] at i bd
  refine ⟨i.re,?_⟩
  unfold trial prediction
  have eq:=integral_re i
  simp only [RCLike.re_to_complex] at eq
  rw [eq,←Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (bd.trans ?_)
  calc
    _ = C/(n:ℝ)^2 := by unfold C;ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

#print axioms uniform_trial
end SelfNormalized.TwoRunBounds.Pop
end
