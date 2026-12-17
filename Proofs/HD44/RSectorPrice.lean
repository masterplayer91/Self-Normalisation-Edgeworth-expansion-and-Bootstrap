import HD44.RSectorSplit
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

variable {b c u s : ℝ} {J : Finset (Fin p)} {L : Fin k → Fin p → Params p}
namespace Sector
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem off_bound (sy : safe D) (J : Finset (Fin p)) (diag : Bool) (i : Fin 3)
    (qp : 0 < q) (sp : 0 < s)
    (vs : List (Params p × ℝ)) (ne : vs ≠ [])
    (j : Fin p) (cap : q ≤ C*s*columnNorm D j)
    (bd : ∀ z ∈ vs,|z.1.1 j| ≤ 2/s ∧ |z.1.2 j| ≤ 2/s)
    (hp : |jet vs (fun z : Params p × ℝ => level D z.1.1 z.1.2 z.2 j) (0,u)| /
      columnNorm D j ≤ B/q) :
    |jet vs (fun z => offset D u J diag i z j) (0,u)| / columnNorm D j ≤
      (4*C+B)/q := by
  have h := smooth_level (u:=((0:Params p),u)) sy contDiffAt_fst.fst
    contDiffAt_fst.snd contDiffAt_snd
  have np := norm_pos sy j
  have r : |jet vs (fun z => raw diag i j z) (0,u)| / columnNorm D j ≤ 4*C/q := by
    refine (div_le_div_of_nonneg_right (raw_bound diag i j sp vs ne bd) np.le).trans ?_
    rw [div_div, div_le_div_iff₀ (mul_pos sp np) qp]
    linarith only [cap]
  have a : |if i = 0 then side J j else 0| ≤ 1 := by
    unfold side; split_ifs <;> norm_num
  simp only [offset]
  rw [jet_aff (raw diag i j).contDiff.contDiffAt (contDiffAt_pi.mp h j) _ _ vs ne]
  refine (div_le_div_of_nonneg_right (abs_sub ..) np.le).trans ?_
  rw [add_div,abs_mul,add_div (4*C) B]
  exact add_le_add r ((div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) a) np.le).trans hp)

theorem dir_bound (G : Controlled D I b) (sy : safe D) (bn : 0 ≤ b)
    (J : Finset (Fin p)) (diag : Bool) (i : Fin 3)
    (qp : 0 < q) (sp : 0 < s)
    (vs : List (Params p × ℝ)) (ne : vs ≠ [])
    (cap : ∀ j, q ≤ C*s*columnNorm D j)
    (bd : ∀ j,∀ z ∈ vs,|z.1.1 j| ≤ 2/s ∧ |z.1.2 j| ≤ 2/s)
    (hp : ∀ j, |jet vs (fun z : Params p × ℝ => level D z.1.1 z.1.2 z.2 j) (0,u)| /
      columnNorm D j ≤ B/q) :
    let z := fun j => jet vs (fun y => direction G u J diag y i j) (0,u)
    Winner.dot z z ≤ b*(4*C+B)^2 * I.card / q^2 := by
  intro z
  let w := fun j => jet vs (fun y => offset D u J diag i y j) (0,u)
  have eq : z = G.map w := jet_linear (off_smooth sy J diag i) G.map vs
  rw [eq]
  refine (G.bound w).trans ?_
  have every (j : Fin p) : (w j / columnNorm D j)^2 ≤ ((4*C+B)/q)^2 := by
    rw [←sq_abs,abs_div,abs_of_pos (norm_pos sy j)]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (norm_pos sy j).le)
      (off_bound sy J diag i qp sp vs ne j (cap j) (bd j) (hp j)) 2
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=I) fun j _ => every j) bn).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul]
  ring

end Sector
end HD44.Six.Counts.SparseRank.Tilt.Jet
