import HD44.GJetUniform
import HD44.GJetFitLevel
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

theorem cover_scale {a : ℝ} (an : 0 ≤ A) (ne : I.Nonempty) (ub : 1 ≤ a)
    (room : a*A ≤ B) : a * cover (table F q) A I ≤ cover (table F q) B I := by
  unfold cover
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ub) an) room I.card)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ ub ne.card_pos.ne') (pow_nonneg an _)

theorem uniform_fit (h : Central n D q η T α) (ep : 0 < η) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (an : 0 ≤ A) (hj : ∀ j,0 ≤ J j) (hd : Dual W I J)
    (hw : ∀ j,incidenceCost F q A j ≤ W.w j)
    (hc : Faces n D q α s J hj L F A) (hi : I.card ≤ order n p) :
    atLevel n D q α η T s J hj L (directDiag D I) ≤
      factor η T K A k * (2 * cover (table F q) A I) ∧
    atLevel n D q α η T s J hj L (direct D I) ≤
      factor η T K A k * (2 * cover (table F q) A I) := by
  have a := uniform_bound h ku law fac loc an hj (incidence_dual hj hd hw) hc hi
  have f : 0 ≤ factor η T K A k := Frame.loss_nn
    (Winner.inv_pos ep (zero_lt_one.trans_le loc.Ap)).le (by unfold Counts.price;positivity) k
  have e := mul_le_mul_of_nonneg_left (face_dual (F:=F) (q:=q) an hj hd) f
  exact ⟨a.1.trans e,a.2.trans e⟩

def FitFaces (Y : Rows n p) (q α : ℝ) (W : Weights p C) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ J : Fin p → ℝ, ∀ hJ : ∀ j,0 ≤ J j, Dual W I J →
      Faces n (trim Y) q α (mu n p) J hJ (lane4 p) F A ∧
      Faces n (trim Y) q α (mu n p) J hJ (lane22 p) F A ∧
      Faces n (trim Y) q α (mu n p) J hJ (lane6 p) F A

theorem fixed_fit_faces (h : Central n (trim Y) q η T α) (ep : 0 < η) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (an : 0 ≤ A) (hw : ∀ j,incidenceCost F q A j ≤ W.w j)
    (hc : FitFaces Y q α W F A)
    (h1 : 1 ≤ H)
    (h4 : |r| * (factor η T K A 4 * 2 / 24) + factor η T K A 4 * 2 / 8 ≤ H)
    (h6 : factor η T K A 6 * 2 / 144 / 2 ≤ H) :
    FixedFit Y q α r η T W F (H*A) := by
  intro I ne hi J hj hd
  obtain ⟨a,b,c⟩ := hc I ne hi J hj hd
  have u := (uniform_fit h ep ku law fac loc an hj hd hw a hi).2
  have v := (uniform_fit h ep ku law fac loc an hj hd hw b hi).1
  have w := (uniform_fit h ep ku law fac loc an hj hd hw c hi).2
  have room := cover_scale (F:=F) (q:=q) an ne h1 le_rfl
  have cp := cover_nn (table_nn F q) an I
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right h4 cp).trans room)
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right u (by norm_num : (0:ℝ) ≤ 24)) (abs_nonneg r))
      (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 8))).trans_eq (by ring)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right h6 cp).trans room)
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right w
      (by norm_num : (0:ℝ) ≤ 144)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end HD44.Six.Counts.SparseRank.Tilt.Jet
