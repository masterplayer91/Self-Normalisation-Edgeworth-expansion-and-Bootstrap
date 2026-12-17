import HD44.GJetWordFaces
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)

def WordFit (Y : Rows n p) (q α : ℝ) (F : Mat p) (A : ℝ) :=
  WordFaces n (trim Y) q α (mu n p) (lane4 p) F A ∧
  WordFaces n (trim Y) q α (mu n p) (lane22 p) F A ∧
  WordFaces n (trim Y) q α (mu n p) (lane6 p) F A

def WordPop (n : ℕ) [NeZero n] (F : Mat p) (q α A : ℝ) :=
  WordFaces n (rowsOf F) q α (√(Dsize n p)) (lane4 p) F A ∧
  WordFaces n (rowsOf F) q α (√(Dsize n p)) (lane6 p) F A

theorem word_fit (an : 0 ≤ A) (h : WordFit Y q α F A) : FitFaces Y q α W F (6*(wordFactor*A)) :=
  plain_fit (mul_nonneg (by unfold wordFactor;positivity) an)
    ⟨words_plain an (single_lane4 p) (by decide) h.1,
     words_plain an (single_lane22 p) (by decide) h.2.1,
     words_plain an (single_lane6 p) (by decide) h.2.2⟩

theorem word_pop (an : 0 ≤ A) (h : WordPop n F q α A) : PopFaces n F q α (6*(wordFactor*A)) :=
  plain_pop (mul_nonneg (by unfold wordFactor;positivity) an)
    ⟨words_plain an (single_lane4 p) (by decide) h.1,
     words_plain an (single_lane6 p) (by decide) h.2⟩

/-- A finite-difference alternative to differentiation under the integral.
The bound need only hold eventually, separately for each direction list. -/
def StencilBound (I : Finset (Fin p)) (q s : ℝ) (L : Fin k → Fin p → Params p)
    (u : ℝ) (g : Params p × ℝ → ℝ) (H : ℝ) :=
  ∀ vs : List (Option (Fin k × Fin p)), vs.length ≤ k →
    (∀ i ∈ vs, Active I i) → ∀ᶠ l in atTop,
      |step (vs.map (unmarked q s L).axis) g (mesh l) (0,u)| ≤ H

theorem word_of_stencil {u : ℝ} {g : Params p × ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g (0,u)) (hc : StencilBound I q s L u g H) :
    WordBound I q s L u g k H := by
  intro vs hl hm
  exact le_of_tendsto (Steps.limit hg _ (tendsto_const_nhds (x:=(0,u)))).abs (hc vs hl hm)

theorem words_of_stencils (h : Central n D q η T α)
    (hc : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      StencilBound I q s L (cut n D q α) (directDiag D I) (cover (table F q) A I) ∧
      StencilBound I q s L (cut n D q α) (direct D I) (cover (table F q) A I)) :
    WordFaces n D q α s L F A := by
  intro I ne hi
  exact ⟨word_of_stencil (directDiag_smooth h hi) (hc I ne hi).1,
    word_of_stencil (direct_smooth h hi) (hc I ne hi).2⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet
