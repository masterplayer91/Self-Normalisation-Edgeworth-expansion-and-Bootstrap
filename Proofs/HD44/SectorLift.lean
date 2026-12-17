import HD44.SignedOrthants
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

structure Lift (D : Rows m p) (I : Finset (Fin p)) where
  map : Vec p → Vec m
  zero : map 0 = 0
  smooth : ContDiff ℝ ∞ map
  right : ∀ x j, j ∈ I → col D j (map x) = x j

def baseSet (D : Rows m p) (I J : Finset (Fin p)) (l₀ : Vec p) : Set (Vec m) :=
  {z | ∀ j ∈ I, l₀ j < side J j * col D j z}

lemma baseSet_meas : MeasurableSet (baseSet D I J l₀) := by
  unfold baseSet
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by unfold col; fun_prop)

namespace Lift
variable (L : Lift D I)

def dirs (J : Finset (Fin p)) (l₀ l a b c : Vec p) : Directions m :=
  ![L.map (fun j => a j + side J j * (l₀ j - l j)),L.map b,L.map c]

lemma proj (J : Finset (Fin p)) (l₀ l a b c : Vec p) (z : Space m) {j : Fin p} (hj : j ∈ I) :
    col D j (shift (L.dirs J l₀ l a b c) z + z.2.2) =
      affine D a b c z j + side J j * (l₀ j - l j) := by
  let θ := L.dirs J l₀ l a b c
  have id : col D j (shift θ z + z.2.2) = col D j (θ 0) + z.1 * col D j (θ 1) +
        z.2.1 * col D j (θ 2) + col D j z.2.2 := by
    simp only [col,Pi.add_apply,shift_eval,add_mul,Finset.sum_add_distrib,mul_sum,mul_assoc]
  rw [id]
  rw [show θ 0 = L.map (fun j => a j + side J j * (l₀ j - l j)) from rfl,
      show θ 1 = L.map b from rfl, show θ 2 = L.map c from rfl, L.right _ j hj,
      L.right _ j hj, L.right _ j hj, affine]
  ring

theorem section_mass (J : Finset (Fin p)) (l₀ l a b c : Vec p) :
    (law m).real (sector D I l a b c J) =
      mass (baseSet D I J l₀) (L.dirs J l₀ l a b c) := by
  unfold mass
  congr 1
  ext z
  simp only [sector,moved,baseSet,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [L.proj J l₀ l a b c z hj]
  unfold side
  split <;> constructor <;> intro h <;> linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l' a' b' c' : E → Vec p} {u : E}

lemma dirs_smooth (J : Finset (Fin p)) (l₀ : Vec p) (hl : ContDiffAt ℝ ∞ l' u)
    (ha : ContDiffAt ℝ ∞ a' u) (hb : ContDiffAt ℝ ∞ b' u) (hc : ContDiffAt ℝ ∞ c' u) :
    ContDiffAt ℝ ∞ (fun v => L.dirs J l₀ (l' v) (a' v) (b' v) (c' v)) u := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · apply L.smooth.contDiffAt.comp
    rw [contDiffAt_pi]
    exact fun j => (contDiffAt_pi.mp ha j).add (contDiffAt_const.mul
      (contDiffAt_const.sub (contDiffAt_pi.mp hl j)))
  · exact L.smooth.contDiffAt.comp u hb
  · exact L.smooth.contDiffAt.comp u hc

include L in
theorem smooth_event (hl : ContDiffAt ℝ ∞ l' u)
    (ha : ContDiffAt ℝ ∞ a' u) (hb : ContDiffAt ℝ ∞ b' u) (hc : ContDiffAt ℝ ∞ c' u)
    (lp : ∀ j ∈ I, 0 < l' u j) (az : a' u = 0) (bz : b' u = 0) (cz : c' u = 0) :
    ContDiffAt ℝ ∞ (fun v => (law m).real (event D I (l' v) (a' v) (b' v) (c' v))) u := by
  have ev : ∀ᶠ v in 𝓝 u, ∀ j ∈ I, 0 ≤ l' v j := by
    rw [eventually_all]
    intro j hj
    exact ((contDiffAt_pi.mp hl j).continuousAt.eventually (lt_mem_nhds (lp j hj))).mono
      fun _ h => le_of_lt h
  have e : (fun v => (law m).real (event D I (l' v) (a' v) (b' v) (c' v))) =ᶠ[𝓝 u]
      fun v => ∑ J ∈ I.powerset, mass (baseSet D I J (l' u))
        (L.dirs J (l' u) (l' v) (a' v) (b' v) (c' v)) := by
    filter_upwards [ev] with v hv
    rw [pieces D _ _ _ hv]
    exact sum_congr rfl fun J _ => L.section_mass _ _ _ _ _ _
  apply ContDiffAt.congr_of_eventuallyEq _ e
  apply ContDiffAt.sum
  intro J _
  have zero : L.dirs J (l' u) (l' u) (a' u) (b' u) (c' u) = 0 := by
    funext i
    fin_cases i <;> simp [dirs,az,bz,cz,L.zero,show (fun _ : Fin p => (0:ℝ)) = (0:Vec p) from rfl]
  have h := smooth_mass (baseSet_meas (D := D) (J := J) (I := I) (l₀ := l' u))
  rw [← zero] at h
  have hh := h.comp u (L.dirs_smooth J (l' u) hl ha hb hc)
  exact hh

end Lift

end Tilt

end HD44.Six.Counts.SparseRank
