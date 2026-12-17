import HD44.DiagonalSteps
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

variable [NeZero p] [NeZero n] {q η T α : ℝ} {Y : Rows n p}

def liftDiag (Y : Rows n p) (q α : ℝ) (I : Finset (Fin p)) (z : Params p) :=
  diagonal n (aug Y z.1 z.2) q α I

theorem Central.diag_smooth (h : Central n Y q η T α) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (liftDiag Y q α I) 0 := by
  obtain ⟨L⟩ := h.reg I hi
  let w := fun z : Params p => (z,α)
  have hw : ContDiffAt ℝ ∞ w 0 := contDiffAt_id.prodMk contDiffAt_const
  have hr := h.smooth_moving.1.comp 0 hw
  have hp : 0 < (moving n Y q ∘ w) 0 := by
    change 0 < moving n Y q (0,α)
    rw [moving_zero]
    exact h.gate.qp.trans h.interior
  exact smooth_hit L h.gate.safeX contDiffAt_fst contDiffAt_snd hr rfl rfl hp

lemma diagonal_row (Y : Rows n p) (q α : ℝ) (i : Fin n) (s t : ℝ) :
    diagonal n (aug Y (s • Y i) (t • Y i)) q α = diagNode Y q α i (s^2+t^2) := by
  have e : gram (aug Y (s • Y i) (t • Y i)) = gram (perturb Y i (s^2+t^2)) := by
    funext j l
    rw [aug_eq,extended_gram,perturb_gram _ _ (by positivity)]
    ring
  unfold diagNode diagonal
  rw [cut_gram e,hits_gram e]

theorem Central.diag_eventually (h : Central n Y q η T α) (i : Fin n)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ k, 0 ≤ s k) :
    ∀ᶠ k in atTop, tally n (diagNode Y q α i (s k)) = α := by
  let v := fun k => ((√(s k) • Y i, (0:Vec p)),α)
  have t : Tendsto v atTop (𝓝 ((0:Params p),α)) := by
    simpa [v] using (((hs.sqrt.smul_const (Y i)).prodMk_nhds
      (tendsto_const_nhds (x := (0:Vec p)))).prodMk_nhds (tendsto_const_nhds (x := α)))
  filter_upwards [t.eventually h.smooth_moving.2] with k hk
  change tally n (diagonal n (aug Y (√(s k) • Y i) 0) q α) = α at hk
  have eq := diagonal_row Y q α i (√(s k)) 0
  rw [Real.sq_sqrt (hp k),zero_smul,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
  rwa [← eq]

theorem Central.guard (h : Central n Y q η T α) (i : Fin n) :
    ∀ᶠ k in atTop, tally n (diagNode Y q α i 0) = α ∧
      tally n (diagNode Y q α i (mesh k)) = α ∧
      tally n (diagNode Y q α i (2*mesh k)) = α := by
  have ht : Tendsto (fun k => 2*mesh k) atTop (𝓝 0) := by simpa using mesh_zero.const_mul 2
  exact (h.diag_eventually i tendsto_const_nhds (fun _ => le_rfl)).and
    ((h.diag_eventually i mesh_zero (fun k => (mesh_pos k).le)).and
      (h.diag_eventually i ht (fun k => mul_nonneg (by norm_num) (mesh_pos k).le)))

end Tilt

end HD44.Six.Counts.SparseRank
