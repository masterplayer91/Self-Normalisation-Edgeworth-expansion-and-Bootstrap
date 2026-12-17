import HD44.GJetLocal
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

/-- Absolute derivative sums through order k, with no marked coordinate. -/
def plain (q s : ℝ) (L : Fin k → Fin p → Params p) (g : Params p × ℝ → ℝ) (u : ℝ) :=
  (axes q s L (fun _ => 0) (fun _ => le_rfl)).cost (0,u) k false g

def PlainFaces (n : ℕ) [NeZero n] (D : Rows m p) (q α s : ℝ)
    (L : Fin k → Fin p → Params p) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.card ≤ order n p →
    plain q s L (directDiag D I) (cut n D q α) ≤ cover (table F q) A I ∧
    plain q s L (direct D I) (cut n D q α) ≤ cover (table F q) A I

theorem plain_marked (sl : SingleLane L) (hk : k ≤ 6) (an : 0 ≤ A)
    {g : Params p × ℝ → ℝ} (hg : Depends I g) (hj : ∀ j,0 ≤ J j) {u : ℝ}
    (hc : plain q s L g u ≤ cover (table F q) A I) :
    (axes q s L J hj).cost (0,u) k true g ≤ face F q (6*A) J I := by
  let d := axes q s L J hj
  have a : 0 ≤ ∑ j ∈ I,J j := sum_nonneg fun j _ => hj j
  have e : d.cost (0,u) k false g = plain q s L g u := d.same_cost (0,u) (axes q s L (fun _ => 0) (fun _ => le_rfl)) rfl k g
  have m := d.mark_bound (0,u) a (depends_local hg sl q s hj) k
  rw [e] at m
  refine m.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_)
  unfold face
  by_cases ne : I.Nonempty
  · have p : (k:ℝ) ≤ 6 := by exact_mod_cast hk
    have r := cover_scale (F:=F) (q:=q) an ne (by norm_num : (1:ℝ) ≤ 6) le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r (add_nonneg zero_le_one a))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cover_nn (table_nn _ _) an _)
    nlinarith only [mul_le_mul_of_nonneg_right p a]
  · simp [not_nonempty_iff_eq_empty.mp ne,cover]

theorem plain_faces (sl : SingleLane L) (hk : k ≤ 6) (an : 0 ≤ A)
    (hc : PlainFaces n D q α s L F A) (hj : ∀ j,0 ≤ J j) : Faces n D q α s J hj L F (6*A) := by
  intro I hi
  exact ⟨plain_marked sl hk an (diag_depends D I) hj (hc I hi).1,
    plain_marked sl hk an (direct_depends D I) hj (hc I hi).2⟩

def PlainFit (Y : Rows n p) (q α : ℝ) (F : Mat p) (A : ℝ) :=
  PlainFaces n (trim Y) q α (mu n p) (lane4 p) F A ∧
  PlainFaces n (trim Y) q α (mu n p) (lane22 p) F A ∧
  PlainFaces n (trim Y) q α (mu n p) (lane6 p) F A

def PlainPop (n : ℕ) [NeZero n] (F : Mat p) (q α A : ℝ) :=
  PlainFaces n (rowsOf F) q α (√(Dsize n p)) (lane4 p) F A ∧
  PlainFaces n (rowsOf F) q α (√(Dsize n p)) (lane6 p) F A

theorem plain_fit (an : 0 ≤ A) (h : PlainFit Y q α F A) : FitFaces Y q α W F (6*A) := by
  intro I _ _ J hj _
  exact ⟨plain_faces (single_lane4 p) (by decide) an h.1 hj,
    plain_faces (single_lane22 p) (by decide) an h.2.1 hj,
    plain_faces (single_lane6 p) (by decide) an h.2.2 hj⟩

theorem plain_pop (an : 0 ≤ A) (h : PlainPop n F q α A) : PopFaces n F q α (6*A) :=
  ⟨plain_faces (single_lane4 p) (by decide) an h.1 (fun _ => le_rfl),
   plain_faces (single_lane6 p) (by decide) an h.2 (fun _ => le_rfl)⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet
