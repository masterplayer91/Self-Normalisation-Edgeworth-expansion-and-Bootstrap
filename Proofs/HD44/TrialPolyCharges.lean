import HD44.TrialPolyLine
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {x : ι → ℝ} {v : ℝ}

def tuple (γ : ι → Slot p) (u : Fin 4 → ι) : Quad p := γ ∘ u

/-- Coordinate bounds recorded per tuple, including repeated labels. -/
structure Cost (γ : ι → Slot p) (ω : Weights p C) (j : Fin p) (S : ℝ) where
  w : (Fin 4 → ι) → ℝ
  nn : ∀ u,0 ≤ w u
  mass : ∑ u,w u ≤ S
  incidence : ∀ k, ∑ u,w u * countLab (tuple γ u) k ≤ S*(ω.w k + if k = j then 1 else 0)

variable {γ : ι → Slot p}

def Cost.bill (W : Cost γ ω j S) : Majorant ω j S :=
  let e := (Fintype.equivFin (Fin 4 → ι)).symm
  { count := Fintype.card (Fin 4 → ι)
    dir := fun u => tuple γ (e u)
    w := fun u => W.w (e u)
    nn := fun u => W.nn (e u)
    mass := (Equiv.sum_comp e W.w).trans_le W.mass
    incidence := fun k => (Equiv.sum_comp e
      (fun u => W.w u * countLab (tuple γ u) k)).trans_le (W.incidence k) }

theorem Cost.eval (W : Cost γ ω j S) (z : Slot p → ℝ) :
    ∑ i,W.bill.w i * |∏ u,z (W.bill.dir i u)| =
      ∑ u,W.w u * |∏ i,z (γ (u i))| :=
  Equiv.sum_comp (Fintype.equivFin (Fin 4 → ι)).symm (fun u =>
    W.w u * |∏ i,z (γ (u i))|)

theorem Cost.fourth (W : Cost γ ω j S) (qp : 0 < q) (hv : v ∈ unitSeg)
    (hf : ContDiffAt ℝ 4 f (v • x))
    (bound : ∀ u,q*|entryD f (v • x) 4 u| ≤ W.w u) :
    q * |iteratedDerivWithin 4 (fun t : ℝ => f (t • x)) unitSeg v| ≤
      ∑ u,W.w u * |∏ i,x (u i)| := by
  rw [line_deriv hv hf le_rfl]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) qp.le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound u) (abs_nonneg _)

theorem line_smooth (f : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (hf : ∀ v ∈ unitSeg, ContDiffAt ℝ 4 f (v • x)) :
    ContDiffOn ℝ 4 (fun t : ℝ => f (t • x)) unitSeg := by
  intro v hv
  exact ((hf v hv).comp v (contDiffAt_id.smul contDiffAt_const)).contDiffWithinAt

end HD44.Six.Counts.SparseRank.TrialPoly
