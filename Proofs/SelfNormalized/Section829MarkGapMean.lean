import SelfNormalized.Section829Pair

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


variable (l:AtLevel w χ d₀ η L F a H h)
include l
omit [NeZero p] in
theorem AtLevel.gap_small_mean (an:AnalysisBound P n 22 C)
    (q:KernelLaw n T w K) (rs:1/(n:ℝ)^2≤η/8) :
    Integrable (movingGap w χ d₀ (moved a h) (1/(n:ℝ)^2)) (sample P n) ∧
    (∫x,movingGap w χ d₀ (moved a h) (1/(n:ℝ)^2) x ∂sample P n)≤
       C*logWeight n/(n:ℝ)^2*(3*boxSum p L):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨bnd,price,re⟩:=l.interval le_rfl rs
  have bs:=boxSum_one p (zero_le_one.trans l.pos)
  have b:1/(n:ℝ)^2≤3*boxSum p L:=by
    have t:1/(n:ℝ)^2≤1:=by rw [div_le_iff₀ (by positivity)];nlinarith [l.nn]
    linarith
  have g:=an (plain n p) _ (Or.inl rfl) bnd (3*boxSum p L) b
  have pr:∀z x, |plain n p x| * ‖gapMode w χ d₀ (moved a h) (1/(n:ℝ)^2) z x‖ ≤
      3*boxSum p L*freqWindow z*sixthWidth x:=by
    intro z x
    rw [plain,abs_one,one_mul]
    have w:1/(n:ℝ)^2≤sixthWidth x:=by unfold sixthWidth;exact le_add_of_nonneg_right (by positivity)
    exact (price x z).trans (mul_le_mul_of_nonneg_left w
      (mul_nonneg (by linarith) (window_nn z)))
  obtain ⟨i,hb⟩:=g pr
  simp only [plain,one_mul,re T K q] at i hb
  exact ⟨i,(le_abs_self _).trans hb⟩

omit [NeZero p] in
theorem AtLevel.gap_wide_mean (an:AnalysisBound P n 22 C)
    (q:KernelLaw n T w K) (rs:1/(n:ℝ)^2≤r) (re:r≤η/8):
    Integrable (fun x=>sixthWidth x*movingGap w χ d₀ (moved a h) r x) (sample P n) ∧
    (∫x,sixthWidth x*movingGap w χ d₀ (moved a h) r x ∂sample P n)≤
       C*logWeight n/(n:ℝ)^2*(3*boxSum p L*r):=by
  obtain ⟨bnd,price,eq⟩:=l.interval rs re
  have bs:=boxSum_one p (zero_le_one.trans l.pos)
  have b:1/(n:ℝ)^2≤3*boxSum p L*r:=
    rs.trans (le_mul_of_one_le_left (le_trans (by positivity) rs) (by linarith))
  have g:=an sixthWidth _ (Or.inr rfl) bnd (3*boxSum p L*r) b
  have pr:∀z x, |sixthWidth x| * ‖gapMode w χ d₀ (moved a h) r z x‖ ≤
      3*boxSum p L*r*freqWindow z*sixthWidth x:=by
    intro z x
    rw [abs_of_pos (sixthWidth_pos x)]
    exact (mul_le_mul_of_nonneg_left (price x z) (sixthWidth_pos x).le).trans_eq (by ring)
  obtain ⟨i,hb⟩:=g pr
  rw [eq T K q] at i hb
  exact ⟨i,(le_abs_self _).trans hb⟩

#print axioms AtLevel.gap_small_mean
#print axioms AtLevel.gap_wide_mean
end SelfNormalized.TwoRunBounds.Pop
end
