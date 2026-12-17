import HD44.GJetGraph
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


def direct (D : Rows m p) (I : Finset (Fin p)) (z : Params p × ℝ) :=
  (law m).real (event D I (level D z.1.1 z.1.2 z.2) (z.1.1+z.1.2) 0 0)
def directDiag (D : Rows m p) (I : Finset (Fin p)) (z : Params p × ℝ) :=
  hits (aug D z.1.1 z.1.2) z.2 I

theorem direct_smooth (h : Central n D q η T α) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (direct D I) (0,cut n D q α) := by
  obtain ⟨L⟩ := h.reg I hi
  have hf : ContDiffAt ℝ ∞ (fun z : Params p × ℝ => z.1.1) (0,cut n D q α) := contDiffAt_fst.fst
  have hg : ContDiffAt ℝ ∞ (fun z : Params p × ℝ => z.1.2) (0,cut n D q α) := contDiffAt_fst.snd
  have hr : ContDiffAt ℝ ∞ (fun z : Params p × ℝ => z.2) (0,cut n D q α) := contDiffAt_snd
  have hl := smooth_level h.gate.safeX hf hg hr
  exact L.smooth_event hl (hf.add hg) (contDiffAt_const (c := (0:Vec p)))
    (contDiffAt_const (c := (0:Vec p))) (fun j _ =>
      mul_pos (h.gate.qp.trans h.interior) (aug_pos h.gate.safeX _ _ j)) (by simp) rfl rfl

theorem directDiag_smooth (h : Central n D q η T α) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (directDiag D I) (0,cut n D q α) := by
  obtain ⟨L⟩ := h.reg I hi
  exact smooth_hit L h.gate.safeX contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd
    rfl rfl (h.gate.qp.trans h.interior)

theorem fixed_jet (h : Central n D q η T α) {g : Params p × ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g (0,cut n D q α)) (vs : List (Params p)) :
    jet vs (restrictGraph (cutSection n D q α) g) 0 =
      iterate (rankFn n D) vs g (0,cut n D q α) := by
  have eq : ∀ᶠ x in 𝓝 (0:Params p), rankFn n D (x,cutSection n D q α x) = α := by
    have c : Continuous (fun x : Params p => (x,α)) := continuous_id.prodMk continuous_const
    exact (c.tendsto 0).eventually h.smooth_moving.2
  have nz : 0 < vert (rankFn n D) (0,cutSection n D q α 0) := by
    rw [cutSection_zero]
    exact h.positive
  have hf : ContDiffAt ℝ ∞ (rankFn n D) (0,cutSection n D q α 0) := by
    rw [cutSection_zero]
    exact smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have res := graph_jet hf (g:=g) (by rw [cutSection_zero]; exact hg)
    h.section_smooth nz.ne' eq vs
  rwa [cutSection_zero] at res

theorem response_jet (h : Central n D q η T α) (hi : I.card ≤ order n p) (vs : List (Params p)) :
    jet vs (response n D q α I) 0 = iterate (rankFn n D) vs (direct D I) (0,cut n D q α) := by
  have e : response n D q α I = restrictGraph (cutSection n D q α) (direct D I) := by
    funext z
    simp only [response,probe_mass,one_smul]
    rfl
  rw [e,fixed_jet h (direct_smooth h hi)]

theorem diag_jet (h : Central n Y q η T α) (hi : I.card ≤ order n p) (vs : List (Params p)) :
    jet vs (liftDiag Y q α I) 0 =
      iterate (rankFn n Y) vs (directDiag Y I) (0,cut n Y q α) :=
  fixed_jet h (directDiag_smooth h hi) vs

end HD44.Six.Counts.SparseRank.Tilt.Jet
