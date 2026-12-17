import HD44.GJetSupport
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

def SingleLane (L : Fin k → Fin p → Params p) :=
  ∀ i j l, l ≠ j → (L i j).1 l = 0 ∧ (L i j).2 l = 0

lemma single_lane4 (p : ℕ) : SingleLane (lane4 p) := by
  intro i j l h
  simp [lane4,v,fstDir,basis,h]

lemma single_lane22 (p : ℕ) : SingleLane (lane22 p) := by
  intro i j l h
  fin_cases i <;> simp [lane22,v,w,fstDir,sndDir,basis,h]

lemma single_lane6 (p : ℕ) : SingleLane (lane6 p) := by
  intro i j l h
  fin_cases i <;> simp [lane6,v,w,fstDir,sndDir,basis,h]

def Depends (I : Finset (Fin p)) (g : Params p × ℝ → ℝ) :=
  ∀ x y : Params p × ℝ, x.2 = y.2 →
    (∀ j ∈ I,x.1.1 j = y.1.1 j ∧ x.1.2 j = y.1.2 j) → g x = g y

theorem direct_depends (D : Rows m p) (I : Finset (Fin p)) : Depends I (direct D I) := by
  intro x y e h
  unfold direct
  congr 1
  ext z
  simp only [event,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp [level,aug_norm,affine,(h j hj).1,(h j hj).2,e]

theorem diag_depends (D : Rows m p) (I : Finset (Fin p)) : Depends I (directDiag D I) := by
  intro x y e h
  unfold directDiag hits
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp only [linCol,aug_norm,e,(h j hj).1,(h j hj).2]
  simp [aug,extendRows,Fin.sum_univ_succ,(h j hj).1,(h j hj).2]

theorem depends_local {g : Params p × ℝ → ℝ} (hg : Depends I g) (sl : SingleLane L)
    (q s : ℝ) (hj : ∀ j,0 ≤ J j) : (axes q s L J hj).Local (∑ j ∈ I,J j) g := by
  intro i
  cases i with
  | none => exact Or.inl (sum_nonneg fun i _ => hj i)
  | some a =>
    obtain ⟨l,j⟩ := a
    by_cases h : j ∈ I
    · exact Or.inl (single_le_sum (f:=J) (fun i _ => hj i) h)
    right
    intro x t
    apply hg
    · simp [axes]
    intro i hi
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [axes,(sl l j i ne).1,(sl l j i ne).2]

end HD44.Six.Counts.SparseRank.Tilt.Jet
