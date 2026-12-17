import HD44.SectorLift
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

def split (z : Vec (m+1)) : ℝ × Vec m := (z 0, fun i => z i.succ)

lemma split_law (m : ℕ) : MeasurePreserving split (freq (m+1)) (N.prod (freq m)) := by
  have e : split (m := m) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0) := by
    funext z
    simp [split,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply,
      Fin.removeNth,Fin.succAbove_zero]
    rfl
  rw [e]
  exact measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => N) 0

def pair (z : Vec (m+2)) : Space m := (z 0, z 1, fun i => z i.succ.succ)
lemma pair_law (m : ℕ) : MeasurePreserving pair (freq (m+2)) (law m) :=
  ((MeasurePreserving.id N).prod (split_law m)).comp (split_law (m+1))

def aug (D : Rows m p) (b c : Vec p) := extendRows D b c 1 1
def level (D : Rows m p) (b c : Vec p) (u : ℝ) : Vec p :=
  fun j => u * columnNorm (aug D b c) j

lemma aug_eq (D : Rows m p) (x y : Vec p) (s t : ℝ) :
    aug D (s • x) (t • y) = extendRows D x y s t := by
  simp [aug,extendRows]

lemma aug_norm (D : Rows m p) (b c : Vec p) (j : Fin p) :
    columnNorm (aug D b c) j = √(columnNorm D j ^ 2 + (b j)^2 + (c j)^2) := by
  letI : NeZero p := ⟨by have := j.isLt; omega⟩
  rw [aug,extended_norm]
  simp

lemma aug_pos (sy : safe D) (b c : Vec p) (j : Fin p) : 0 < columnNorm (aug D b c) j := by
  rw [aug_norm]
  have e := sy j
  exact Real.sqrt_pos.mpr (by positivity)

lemma aug_hit (sy : safe D) (b c : Vec p) (I : Finset (Fin p)) (u : ℝ) :
    hits (aug D b c) u I = (law m).real (event D I (level D b c u) 0 b c) := by
  rw [← (pair_law m).measureReal_preimage meas_event.nullMeasurableSet]
  unfold hits
  congr 1
  ext z
  simp only [Set.mem_preimage,Set.mem_setOf_eq,event,linCol,level]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  have hp := aug_pos sy b c j
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
  have eq : (∑ i, z i * aug D b c i j) = affine D 0 b c (pair z) j := by
    simp only [aug,extendRows,one_smul,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      affine,col,pair,Pi.zero_apply,Fin.succ_zero_eq_one]
    ring
  rw [eq]

lemma probe_mass (D : Rows m p) (x y : Vec p) (n : ℕ) (q a s t : ℝ) (I : Finset (Fin p)) :
    probe n q a D x y s t I =
      (law m).real (event D I
        (level D (s • x) (t • y) (cut n (aug D (s • x) (t • y)) q a))
        (s • x + t • y) 0 0) := by
  let S := {z : Vec m | ∀ j ∈ I, cut n (extendRows D x y s t) q a *
    columnNorm (extendRows D x y s t) j < |(∑ i,z i * D i j) + s * x j + t * y j|}
  have eq : event D I (level D (s • x) (t • y) (cut n (aug D (s • x) (t • y)) q a))
      (s • x + t • y) 0 0 = Set.univ ×ˢ (Set.univ ×ˢ S) := by
    ext z
    simp [event,level,aug_eq,affine,col,S,add_assoc]
  rw [eq]
  change (freq m).real S = _
  simp [measureReal_def,law,Measure.prod_prod]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → Vec p} {r : E → ℝ} {u : E}

theorem smooth_level (sy : safe D) (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u)
    (hr : ContDiffAt ℝ ∞ r u) :
    ContDiffAt ℝ ∞ (fun v => level D (f v) (g v) (r v)) u := by
  rw [contDiffAt_pi]
  intro j
  simp only [level,aug_norm]
  refine hr.mul (ContDiffAt.sqrt ((contDiffAt_const.add ((contDiffAt_pi.mp hf j).pow 2)).add
    ((contDiffAt_pi.mp hg j).pow 2)) ?_)
  have e := sy j
  positivity

theorem smooth_hit (L : Lift D I) (sy : safe D) (hf : ContDiffAt ℝ ∞ f u)
    (hg : ContDiffAt ℝ ∞ g u) (hr : ContDiffAt ℝ ∞ r u) (fz : f u = 0)
    (gz : g u = 0) (rp : 0 < r u) :
    ContDiffAt ℝ ∞ (fun v => hits (aug D (f v) (g v)) (r v) I) u := by
  simp only [aug_hit sy]
  exact L.smooth_event (smooth_level sy hf hg hr) contDiffAt_const hf hg
    (fun j _ => mul_pos rp (aug_pos sy _ _ j)) rfl fz gz

end Tilt

end HD44.Six.Counts.SparseRank
