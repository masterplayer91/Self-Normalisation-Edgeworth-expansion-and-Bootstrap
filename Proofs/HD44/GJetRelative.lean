import HD44.GJetScalar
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

theorem fixed_zero (h : Central n D q η T α) (I : Finset (Fin p)) :
    direct D I (0,cut n D q α) = diagonal n D q α I ∧
    directDiag D I (0,cut n D q α) = diagonal n D q α I := by
  constructor
  · have a := response_eq D 0 0 n q α I 0 0
    rw [probe_zero h.gate.safeX,resp_graph] at a
    simpa only [zero_smul,add_zero,restrictGraph,cutSection_zero] using a
  · have e : gram (aug D 0 0) = gram D := by funext i j; simp [aug,extended_gram]
    change hits (aug D 0 0) (cut n D q α) I = _
    rw [hits_gram e]
    rfl

/-- Only nonempty active words. The right side uses the probability of this
very Gaussian event at the fixed reference threshold. -/
def Relative (n : ℕ) [NeZero n] (D : Rows m p) (q α s : ℝ)
    (L : Fin k → Fin p → Params p) (B : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ vs : List (Option (Fin k × Fin p)), vs ≠ [] → vs.length ≤ k →
      (∀ i ∈ vs, Active I i) →
        let dir := vs.map (unmarked q s L).axis
        let z := ((0:Params p),cut n D q α)
        let H := B^I.card * |diagonal n D q α I|
        |jet dir (directDiag D I) z| ≤ H ∧ |jet dir (direct D I) z| ≤ H

theorem relative_words (h : Central n D q η T α) (bp : 1 ≤ B)
    (base : ∀ I : Finset (Fin p), I.card ≤ order n p →
      |diagonal n D q α I| ≤ cover (table F q) A I)
    (hc : Relative n D q α s L B) : WordFaces n D q α s L F (B*A) := by
  intro I ne hi
  have u : B^I.card * |diagonal n D q α I| ≤ cover (table F q) (B*A) I := by
    refine (mul_le_mul_of_nonneg_left (base I hi) (pow_nonneg (zero_le_one.trans bp) _)).trans_eq ?_
    rw [cover,cover,mul_pow,mul_assoc]
  have v := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ bp)).trans u
  constructor
  · intro vs hl hm
    by_cases a : vs = []
    · subst vs
      simpa [jet,(fixed_zero h I).2] using v
    exact (hc I ne hi vs a hl hm).1.trans u
  · intro vs hl hm
    by_cases a : vs = []
    · subst vs
      simpa [jet,(fixed_zero h I).1] using v
    exact (hc I ne hi vs a hl hm).2.trans u

theorem pop_relative_words (h : Central n (rowsOf F) q η T α) (bp : 1 ≤ B)
    (law : Laws P M κ K β ρ) (fac : Factor P F)
    (hc : Relative n (rowsOf F) q α s L B) : WordFaces n (rowsOf F) q α s L F B := by
  simpa only [mul_one] using relative_words h bp (fun I _ => pop_major law fac h.interior.le I) hc

theorem fit_relative_words (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η α) (bp : 1 ≤ B)
    (hc : Relative n (trim Y) q α s L B) :
    WordFaces n (trim Y) q α s L F (B*fittedBase M T κ) := by
  have h := fitted_central mn ep kp ku law loc lo rs design pa
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed reg.small design mn (show (1:ℝ) ≤ 4 by norm_num)
  exact relative_words h bp (cut_diagonal mn ep kp ku law fac loc lo rs cl pa).2.2 hc

end HD44.Six.Counts.SparseRank.Tilt.Jet
