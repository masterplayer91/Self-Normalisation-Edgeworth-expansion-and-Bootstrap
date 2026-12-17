import HD44.SmoothCut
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

variable [NeZero p] [NeZero m] [NeZero n] {q η T α M κ K β ρ δ : ℝ}
  {P : RowLaw p} {F : Mat p} {Y : Rows n p}

theorem fitted_central (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η α) :
    Central n (trim Y) q η T α := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have ctrl := uniform_control mn ep kp ku law loc lo rs cl
  exact central ctrl.gate (fit_regular mn kp law r cl) ctrl.size ctrl.bound pa

theorem pop_central (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) (r : Regime n p M κ)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4) (pa : padded η α) :
    Central n (rowsOf F) q η T α := by
  refine central (population_gate kp ku ep law fac loc pos) (pop_regular kp law fac) sm ?_ pa
  intro s qs
  rw [cdfAt,population_hits law.std fac]
  exact population_error ku law fac loc r qs

lemma moving_zero (D : Rows m p) (q α : ℝ) :
    moving n D q (0,α) = cut n D q α := by
  apply cut_gram
  funext i j
  simp [aug,extended_gram]

abbrev Inputs (p : ℕ) := Params p × ℝ × ℝ

def liftedProbe (n : ℕ) (q α : ℝ) (D : Rows m p) (I : Finset (Fin p)) (z : Inputs p) :=
  probe n q α D z.1.1 z.1.2 z.2.1 z.2.2 I

theorem Central.smooth_probe (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (v : Params p) : ContDiffAt ℝ ∞ (liftedProbe n q α D I) (v,0,0) := by
  obtain ⟨L⟩ := h.reg I hi
  let f := fun z : Inputs p => z.2.1 • z.1.1
  let g := fun z : Inputs p => z.2.2 • z.1.2
  let w := fun z => ((f z,g z),α)
  let z₀ := (v,(0:ℝ),(0:ℝ))
  have hf : ContDiffAt ℝ ∞ f z₀ := contDiffAt_snd.fst.smul contDiffAt_fst.fst
  have hg : ContDiffAt ℝ ∞ g z₀ := contDiffAt_snd.snd.smul contDiffAt_fst.snd
  have hw : ContDiffAt ℝ ∞ w z₀ := (hf.prodMk hg).prodMk contDiffAt_const
  have ew : w z₀ = (0,α) := by simp [w,z₀,f,g,Prod.mk_zero_zero]
  have hm := h.smooth_moving.1
  rw [← ew] at hm
  have hr := hm.comp z₀ hw
  have rp : 0 < (moving n D q ∘ w) z₀ := by
    rw [Function.comp_apply,ew,moving_zero]
    exact h.gate.qp.trans h.interior
  have hl := smooth_level h.gate.safeX hf hg hr
  have e := L.smooth_event hl (hf.add hg) (contDiffAt_const (c := (0:Vec p)))
    (contDiffAt_const (c := (0:Vec p))) (fun j _ => mul_pos rp (aug_pos h.gate.safeX _ _ j))
    (by simp [f,g,z₀]) rfl rfl
  unfold liftedProbe
  simp only [probe_mass]
  exact e

end Tilt

end HD44.Six.Counts.SparseRank
