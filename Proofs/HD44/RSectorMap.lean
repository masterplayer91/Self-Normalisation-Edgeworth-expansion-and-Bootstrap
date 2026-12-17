import HD44.RSectorLinear
import HD44.RLevelAxes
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


def along1 (j : Fin p) : (Params p × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.fst ℝ (Vec p) (Vec p)).comp
      (ContinuousLinearMap.fst ℝ (Params p) ℝ))

def along2 (j : Fin p) : (Params p × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℝ (Vec p) (Vec p)).comp
      (ContinuousLinearMap.fst ℝ (Params p) ℝ))

def raw (diag : Bool) (i : Fin 3) (j : Fin p) : (Params p × ℝ) →L[ℝ] ℝ :=
  if diag then ![0, along1 j, along2 j] i else ![along1 j + along2 j,0,0] i

theorem raw_point {z : Params p × ℝ} (diag : Bool) (i : Fin 3) (j : Fin p)
    (sp : 0 < s) (h : |z.1.1 j| ≤ 2/s ∧ |z.1.2 j| ≤ 2/s) :
    |raw diag i j z| ≤ 4/s := by
  have a : |z.1.1 j + z.1.2 j| ≤ 4/s := by
    refine (abs_add_le ..).trans ((add_le_add h.1 h.2).trans_eq ?_)
    ring
  have b : 0 ≤ 4/s := by positivity
  have c : 2/s ≤ 4/s := by gcongr;norm_num
  cases diag <;> fin_cases i <;> simp [raw,along1,along2] <;>
    first | exact b | exact a | exact h.1.trans c | exact h.2.trans c

theorem jet_zero (vs : List E) (x : E) : jet vs (fun _ => 0) x = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have a : along v (fun _ => (0:ℝ)) = fun _ => 0 := by funext x; simp [along]
    rw [jet,a,ih]

theorem raw_bound (diag : Bool) (i : Fin 3) (j : Fin p)
    (sp : 0 < s) (vs : List (Params p × ℝ)) (ne : vs ≠ [])
    (bd : ∀ z ∈ vs, |z.1.1 j| ≤ 2/s ∧ |z.1.2 j| ≤ 2/s) :
    |jet vs (fun z => raw diag i j z) (0,u)| ≤ 4/s := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    have a : along v (fun z => raw diag i j z) = fun _ => raw diag i j v := by
      funext x
      rw [along,(raw diag i j).hasFDerivAt.fderiv]
    rw [jet,a]
    cases vs with
    | nil => exact raw_point diag i j sp (bd v (by simp))
    | cons w ws =>
      have e : along w (fun _ => raw diag i j v) = fun _ => 0 := by funext x; simp [along]
      rw [jet,e,jet_zero,abs_zero]
      positivity

def threshold (D : Rows m p) (u : ℝ) : Vec p := fun j => u * columnNorm D j

def offset (D : Rows m p) (u : ℝ) (J : Finset (Fin p)) (diag : Bool)
    (i : Fin 3) (z : Params p × ℝ) : Vec p :=
  fun j => raw diag i j z + (if i = 0 then side J j else 0) *
    (threshold D u j - level D z.1.1 z.1.2 z.2 j)

def direction (G : Controlled D I b) (u : ℝ) (J : Finset (Fin p)) (diag : Bool)
    (z : Params p × ℝ) : Directions m :=
  fun i => G.map (offset D u J diag i z)

theorem off_smooth (sy : safe D) (J : Finset (Fin p)) (diag : Bool) (i : Fin 3) :
    ContDiffAt ℝ ∞ (offset D u J diag i) (0,u) := by
  have hl := smooth_level (u:=((0:Params p),u)) sy contDiffAt_fst.fst
    contDiffAt_fst.snd contDiffAt_snd
  rw [contDiffAt_pi]
  intro j
  exact (raw diag i j).contDiff.contDiffAt.add (contDiffAt_const.mul
    (contDiffAt_const.sub (contDiffAt_pi.mp hl j)))

theorem dir_smooth (G : Controlled D I b) (sy : safe D) (J : Finset (Fin p)) (diag : Bool) :
    ContDiffAt ℝ ∞ (direction G u J diag) (0,u) := by
  rw [contDiffAt_pi]
  intro i
  exact G.map.contDiff.contDiffAt.comp _ (off_smooth sy J diag i)

end Sector
end HD44.Six.Counts.SparseRank.Tilt.Jet
