import HD44.GJetLinear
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


/-- The moving cutoff and scatter depend on the scaled directions, not
on the scalar representation used by the stencils. -/
def response (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) (z : Params p) :=
  probe n q α D z.1 z.2 1 1 I

theorem response_smooth (h : Central n D q η T α) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (response n D q α I) 0 := by
  obtain ⟨L⟩ := h.reg I hi
  let w := fun z : Params p => (z,α)
  have hw : ContDiffAt ℝ ∞ w 0 := contDiffAt_id.prodMk contDiffAt_const
  have hr := h.smooth_moving.1.comp 0 hw
  have hp : 0 < (moving n D q ∘ w) 0 := by
    change 0 < moving n D q (0,α)
    rw [moving_zero]
    exact h.gate.qp.trans h.interior
  have hf : ContDiffAt ℝ ∞ (fun z : Params p => z.1) 0 := contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun z : Params p => z.2) 0 := contDiffAt_snd
  have hl := smooth_level h.gate.safeX hf hg hr
  have e := L.smooth_event hl (hf.add hg) (contDiffAt_const (c := (0:Vec p)))
    (contDiffAt_const (c := (0:Vec p))) (fun j _ => mul_pos hp (aug_pos h.gate.safeX _ _ j))
    (by simp) rfl rfl
  unfold response
  simp only [probe_mass,one_smul]
  exact e

def fstDir (x : Vec p) : Params p := (x,0)
def sndDir (x : Vec p) : Params p := (0,x)

theorem response_eq (D : Rows m p) (x y : Vec p) (n : ℕ) (q α : ℝ) (I : Finset (Fin p))
    (s t : ℝ) :
    response n D q α I (0+s • fstDir x+t • sndDir y) = probe n q α D x y s t I := by
  simp [response,probe_mass,fstDir,sndDir]

theorem fourth_response (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x : Vec p) :
    d4 n q α D x I =
      jet [fstDir x,fstDir x,fstDir x,fstDir x] (response n D q α I) 0 / 24 := by
  have hm := four_limit (response_smooth h hi) (fstDir x)
  have e (s : ℝ) : response n D q α I (0+s • fstDir x) = probe n q α D x 0 s 0 I := by
    simpa only [zero_smul,add_zero] using response_eq D x 0 n q α I s 0
  simp_rw [e] at hm
  exact tendsto_nhds_unique (h.fourth_tendsto x hi) hm

theorem paired_response (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x y : Vec p) :
    d33 n q α D x y I =
      jet (pair3 (fstDir x) (sndDir y)) (response n D q α I) 0 / 144 := by
  have hm := mixed_limit (response_smooth h hi) (fstDir x) (sndDir y)
  simp_rw [response_eq] at hm
  exact tendsto_nhds_unique (h.paired_tendsto x y hi) hm

end HD44.Six.Counts.SparseRank.Tilt.Jet
