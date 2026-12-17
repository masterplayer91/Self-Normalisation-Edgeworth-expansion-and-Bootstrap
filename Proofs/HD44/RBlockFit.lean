import HD44.RBlockRaw
import HD44.RBlockCosts
import HD44.RLevelFaceTrial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff

def uniformPrice (η T κ : ℝ) := costPrice T (wordPrice η T (4/κ))
def outerPrice (η M K T κ : ℝ) :=
  Counts.price K T (uniformPrice η T κ * fittedBase M T κ)+1

theorem uniformPrice_one (η κ : ℝ) (tu : 1 ≤ T) :
    1 ≤ uniformPrice η T κ := costPrice_one tu (wordPrice_one ..)

theorem outerPrice_nn (η M K T κ : ℝ) : 0 ≤ outerPrice η M K T κ :=
  add_nonneg (exp_pos _).le zero_le_one

theorem fitted_words (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (reg : Regime n p M κ) (eq : scatterAt Y x₀ = gram D)
    (cl : closeGram P M 4 D) (h : Tilt.Central n D q η T t)
    (I : Finset (Fin p)) (ne : I.Nonempty) (hi : I.card ≤ order n p)
    (vs : List (Option (Coord p))) (len : vs.length ≤ 4) :
    |jet (vs.map (stretched n p q)) (block Y x₀ I) (0,cut n D q t)| ≤
      wordPrice η T (4/κ) ^ I.card * |diagonal n D q t I| := by
  obtain ⟨L⟩ := Tilt.Jet.controlled_fit mn kp law reg cl hi
  have nl (i) : (n:ℝ)/2 ≤ gram D i i := by
    have hh := (fitted_output_window law.std loc eq cl reg.cap h i).2.1
    rw [eq] at hh
    have pos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    linarith only [(le_div_iff₀ pos).mp hh]
  have bn : 0 ≤ 4/κ := by positivity
  exact block_raw eq h.gate.safeX nl (level_pos loc.Ap) (location_lower loc)
    h.interior.le bn ne L (Tilt.Jet.diagonal_below h loc bn ne L) vs len

theorem fitted_blocks (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (design : Mill.design P M Y) :
    SegmentBlocks Y (trim Y) 0 q t (uniformPrice η T κ) ∧
    CenterBlocks Y (trim Y) q t (uniformPrice η T κ) := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have h := Tilt.fitted_central mn ep kp ku law loc lo rs design pa
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  have w := fitted_words mn kp law loc r eq cl h
  exact ⟨segment_of_words eq h loc (wordPrice_one ..) w,center_of_words eq h loc (wordPrice_one ..) w⟩

theorem fitted_line (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t) (design : Mill.design P M Y)
    (ξ : Vec n) (hw : ∀ i, |ξ i| ≤ 4) (hz : calm Y M 4 ξ) (v : ℝ) (hv : v ∈ unitSeg) :
    SegmentBlocks Y (interpolate Y ξ v) (v • direction Y ξ) q t (uniformPrice η T κ) := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have rg := reg_of_limit mn ep law.std rl design
  have cl := close_curve rg hw hz hv
  have h := curve_central mn ep kp ku law loc lo rs pa rg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction,interpolate_gram Y ξ hv]
  exact segment_of_words eq h loc (wordPrice_one ..) (fitted_words mn kp law loc r eq cl h)

end Counts.SparseRank.TrialPoly
end HD44.Six
