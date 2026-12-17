import HD44.GaussianRelative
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
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}

def LaneSize (L : Fin k → Fin p → Params p) :=
  ∀ i r j, |(L i r).1 j| ≤ 2 ∧ |(L i r).2 j| ≤ 2

lemma size_lane4 (p : ℕ) : LaneSize (lane4 p) := by
  intro i r j
  by_cases h : j = r <;> norm_num [lane4,v,fstDir,basis,h]

lemma size_lane22 (p : ℕ) : LaneSize (lane22 p) := by
  intro i r j
  fin_cases i <;> by_cases h : j = r <;> norm_num [lane22,v,w,fstDir,sndDir,basis,h]

lemma size_lane6 (p : ℕ) : LaneSize (lane6 p) := by
  intro i r j
  fin_cases i <;> by_cases h : j = r <;> norm_num [lane6,v,w,fstDir,sndDir,basis,h]

theorem axis_size (qp : 0 < q) (sp : 0 < s) (h : LaneSize L) (j : Fin p)
    (a : Option (Fin k × Fin p)) :
    let v := (unmarked q s L).axis a
    |v.1.1 j| ≤ 2/s ∧ |v.1.2 j| ≤ 2/s ∧ |v.2| ≤ 1/q := by
  rcases a with _|⟨i,r⟩
  · simp [unmarked,axes,one_div,abs_of_pos (inv_pos.mpr qp)]; positivity
  have a := mul_le_mul_of_nonneg_left (h i r j).1 (inv_nonneg.mpr sp.le)
  have b := mul_le_mul_of_nonneg_left (h i r j).2 (inv_nonneg.mpr sp.le)
  simp only [unmarked,axes,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    abs_mul,abs_inv,abs_of_pos sp,abs_zero]
  rw [div_eq_inv_mul]
  exact ⟨a,b,by positivity⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet
