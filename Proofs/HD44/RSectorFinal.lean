import HD44.RSectorPrice
import HD44.RLevel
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


def sectorCost (b c C : ℝ) := b*(4*C+levelPrice c C)^2

theorem sectorCost_nn (bn : 0 ≤ b) (c C : ℝ) : 0 ≤ sectorCost b c C :=
  mul_nonneg bn (sq_nonneg _)

/-- A single linear lift works for every sign pattern. Its squared jet cost
scales with the number of active columns and is independent of ambient rank. -/
theorem sectors (lift : Controlled D I b) (sy : safe D) (bn : 0 ≤ b)
    (cp : 0 < c) (cq : c ≤ q) (sp : 0 < s) (cu : 1 ≤ C) (up : 0 < u) (uc : u ≤ C*q)
    (qs : ∀ j, q ≤ C*s*columnNorm D j) (axes : LaneSize L) (diag : Bool) :
    ∃ θ : Finset (Fin p) → Params p × ℝ → Directions m,
      ((if diag then directDiag D I else direct D I) =ᶠ[𝓝 ((0:Params p),u)]
        fun y => ∑ J ∈ I.powerset, mass (baseSet D I J (fun j => u*columnNorm D j)) (θ J y)) ∧
      ∀ J, ContDiffAt ℝ ∞ (θ J) (0,u) ∧ θ J (0,u) = 0 ∧
        ∀ vs : List (Option (Fin k × Fin p)), vs ≠ [] → vs.length ≤ 6 → ∀ i : Fin 3,
          let z := fun j => Steps.jet (vs.map (unmarked q s L).axis) (fun y => θ J y i j) (0,u)
          Winner.dot z z ≤ sectorCost b c C * I.card / q^2 := by
  refine ⟨fun J => Sector.direction lift u J diag,Sector.local_split lift sy up diag,?_⟩
  intro J
  refine ⟨Sector.dir_smooth lift sy J diag,Sector.dir_zero lift sy J diag,?_⟩
  intro vs ne len i
  let ws := vs.map (unmarked q s L).axis
  have wn : ws ≠ [] := by simpa [ws] using ne
  have wl : ws.length ≤ 6 := by simpa [ws] using len
  have qp := cp.trans_le cq
  have bd (j : Fin p) : ∀ v ∈ ws, |v.1.1 j| ≤ 2/s ∧ |v.1.2 j| ≤ 2/s ∧ |v.2| ≤ 1/q := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact axis_size qp sp axes j a
  exact Sector.dir_bound lift sy bn J diag i qp sp ws wn qs
    (fun j v hv => ⟨(bd j v hv).1,(bd j v hv).2.1⟩)
    (fun j => level_bound cp cq sp cu up uc (Sector.norm_pos sy j) (qs j) wn wl (bd j))

/-- Transfer a relative Gaussian mass estimate to the full union of sectors.
The sectors' base measures sum to the diagonal hit probability exactly. -/
theorem sector_jet [NeZero m] [NeZero p] {H : ℝ}
    (lift : Controlled D I b) (sy : safe D) (bn : 0 ≤ b)
    (cp : 0 < c) (cq : c ≤ q) (sp : 0 < s) (cu : 1 ≤ C) (up : 0 < u) (uc : u ≤ C*q)
    (qs : ∀ j, q ≤ C*s*columnNorm D j) (axes : LaneSize L) (diag : Bool)
    (vs : List (Option (Fin k × Fin p))) (hp : 0 ≤ H)
    (estimate : ∀ (J : Finset (Fin p)) (θ : Params p × ℝ → Directions m),
      let S := baseSet D I J (fun j => u*columnNorm D j)
      J ∈ I.powerset → MeasurableSet S → ContDiffAt ℝ ∞ θ (0,u) → θ (0,u) = 0 →
      (∀ ws : List (Option (Fin k × Fin p)), ws ≠ [] → ws.length ≤ 6 → ∀ i : Fin 3,
        let z := fun j => Steps.jet (ws.map (unmarked q s L).axis) (fun y => θ y i j) (0,u)
        Winner.dot z z ≤ sectorCost b c C * I.card / q^2) →
      |Steps.jet (vs.map (unmarked q s L).axis) (fun y => mass S (θ y)) (0,u)| ≤
        H^I.card * (Winner.freq m).real S) :
    |Steps.jet (vs.map (unmarked q s L).axis) (if diag then directDiag D I else direct D I) (0,u)| ≤
      H^I.card * |hits D u I| := by
  obtain ⟨θ,eq,hθ⟩ := sectors lift sy bn cp cq sp cu up uc qs axes diag
  let S := fun J => baseSet D I J (fun j => u*columnNorm D j)
  let f := fun J y => mass (S J) (θ J y)
  have smooth (J) (_ : J ∈ I.powerset) : ContDiffAt ℝ ∞ (f J) (0,u) := by
    have z := smooth_mass (S:=S J) baseSet_meas
    rw [←(hθ J).2.1] at z
    exact z.comp _ (hθ J).1
  rw [jet_near eq, Sector.jet_finite I.powerset f smooth]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun J hj =>
    estimate J (θ J) hj baseSet_meas (hθ J).1 (hθ J).2.1 (hθ J).2.2)).trans ?_)
  rw [← mul_sum]
  change H^I.card * (∑ J ∈ I.powerset,(Winner.freq m).real
    (baseSet D I J (Sector.threshold D u))) ≤ _
  rw [Sector.sum_mass sy up]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hp _)

end HD44.Six.Counts.SparseRank.Tilt.Jet
