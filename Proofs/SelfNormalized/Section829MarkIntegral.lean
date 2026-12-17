import SelfNormalized.Section829MarkDiff
import SelfNormalized.Section828Integrate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


def rawMark (g:RankPlane p→ℂ) (x:Rows n p):ℝ:=(∫z,g z*liftMark z x).re

variable [NeZero n] [NeZero p] {g f:RankPlane p→ℂ}

theorem liftMark_estimate (cp:0<κ/4) (vn:0≤V) (bn:0≤B)
    (wt:spectralWeight volume (κ/4) m n V g) (fm:Measurable f)
    (bd:∀z,‖f z‖≤B*freqAmp z^12*markDecay κ n z):
    Integrable (fun z=>g z*f z) volume ∧ |(∫z,g z*f z).re|≤B*weightedCost (κ/4) m V:=by
  obtain ⟨i,h⟩:=comb_integral cp vn bn wt fm bd
  exact ⟨i,(Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans h)⟩

theorem MarkSafe.raw_size (cp:0<κ/4) (vn:0≤V)
    (wt:spectralWeight volume (κ/4) m n V g) (h:MarkSafe κ x):
    Integrable (fun z=>g z*liftMark z x) volume ∧
    |rawMark g x|≤2*leadCost ((p:ℝ)*2)*weightedCost (κ/4) m V*√(sixthWidth x):=by
  have kn:=leadCost_pos (by positivity:0≤(p:ℝ)*2)
  obtain ⟨i,v⟩:=liftMark_estimate cp vn
    (by positivity:0≤2*leadCost ((p:ℝ)*2)*√(sixthWidth x)) wt (liftMark_meas x) h.lift_size
  exact ⟨i,v.trans_eq (by ring)⟩

theorem MarkSafe.raw_near (cp:0<κ/4) (vn:0≤V)
    (wt:spectralWeight volume (κ/4) m n V g) (h:MarkSafe κ x):
    |rawMark g x-(∫z,g z*markJet z x).re|≤(128*weightedCost (κ/4) m V)*sixthWidth x:=by
  have s:=sixthWidth_pos x
  have i:=(h.raw_size cp vn wt).1
  rw [rawMark,←Complex.sub_re,←integral_sub i (mark_integrable wt x)]
  simp only [←mul_sub]
  have l:=liftMark_estimate cp vn (by positivity:0≤128*sixthWidth x) wt
    ((liftMark_meas x).sub (markJet_slice_meas x)) h.lift_diag
  exact l.2.trans_eq (by ring)

theorem MarkSafe.raw_lip (cp:0<κ/4) (vn:0≤V)
    (wt:spectralWeight volume (κ/4) m n V g) (hx:MarkSafe κ x) (hy:MarkSafe κ y):
    |rawMark g x-rawMark g y|≤(1+5*coeffCost p)*weightedCost (κ/4) m V*‖nonlin x-nonlin y‖:=by
  have xp:=(hx.raw_size cp vn wt).1
  have yp:=(hy.raw_size cp vn wt).1
  rw [rawMark,rawMark,←Complex.sub_re,←integral_sub xp yp]
  simp only [←mul_sub]
  have c:=coeffCost_pos p
  have l:=liftMark_estimate cp vn (by positivity:0≤(1+5*coeffCost p)*‖nonlin x-nonlin y‖) wt
    ((liftMark_meas x).sub (liftMark_meas y)) (hx.lift_lip hy)
  exact l.2.trans_eq (by ring)

#print axioms MarkSafe.raw_near
#print axioms MarkSafe.raw_lip
end SelfNormalized.TwoRunBounds.Pop
end
