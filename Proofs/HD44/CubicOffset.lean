import HD44.CubicLabels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

def phase (j : Fin p) (s : ℝ) (x : Rows n p) := signed s j x - d.face x
def slopeCoeff (j : Fin p) (s : ℝ) (x : Rows n p) :=
  combine n j s (d.grad x)

theorem phase_change {x y : Rows n p} (j : Fin p) (s : ℝ)
    (ok : ∀ l,l ∉ S → y l = x l) :
    d.phase j s y = d.phase j s x -
      (∑ l ∈ S,poly (d.slopeCoeff j s x) (clip n (x l))) +
      (∑ l ∈ S,poly (d.slopeCoeff j s x) (clip n (y l))) +
      ∑ e : Tags S,d.errorTerm x y e := by
  have g : ∑ l ∈ S, (clip n (y l) j - clip n (x l) j) =
      ∑ l, (clip n (y l) j - clip n (x l) j) := by
    apply sum_subset (subset_univ _);intro l _ hn;simp [ok l hn]
  rw [sum_sub_distrib,sum_sub_distrib] at g
  have h := d.change_face ok
  rw [sum_sub_distrib] at h
  rw [d.sum_tags]
  simp only [phase,slopeCoeff,poly_combined,sum_sub_distrib,←mul_sum]
  have a : signed s j y - signed s j x =
      s/√(n:ℝ) * ((∑ l ∈ S, clip n (y l) j) - ∑ l ∈ S,clip n (x l) j) := by
    rw [g];unfold signed trim clip;ring
  linarith only [h,a]

def choices (n : ℕ) (S : Finset (Fin n)) (H : ℝ) (l : Fin n) :=
  if l ∈ S then d.gate n H else ∅
theorem choices_m (n : ℕ) [NeZero n] (S : Finset (Fin n)) (H : ℝ) (l : Fin n) :
    MeasurableSet (d.choices n S H l) := by
  by_cases h : l ∈ S <;> simp [choices,h,gate_m]

theorem moving {S : Finset (Fin n)} (x : Rows n p) (H : ℝ) :
    active (d.choices n S H) x ⊆ S := by
  intro l hl
  by_contra u
  simpa [active_mem,choices,u] using hl

theorem phase_swap (x y : Rows n p) (fi : i ∉ S) (fk : k ∉ S) (H : ℝ)
    (z : Vec p × Vec p) (j : Fin p) (s : ℝ) :
    let G := d.choices n S H
    let w := frozen i k z x
    let h := d.slopeCoeff j s w
    d.phase j s (frozen i k z (mix G x y)) = d.phase j s w -
      (∑ l ∈ active G x,poly h (clip n (x l))) +
      (∑ l ∈ active G x,poly h (clip n (mix G x y l))) +
      ∑ e : Tags (active G x),d.errorTerm w (frozen i k z (mix G x y)) e := by
  let G := d.choices n S H
  have ok (l : Fin n) (hn : l ∉ active G x) :
      frozen i k z (mix G x y) l = frozen i k z x l := by
    have u : x l ∉ G l := by simpa [active_mem] using hn
    simp [frozen,update2,setAt,mix,Accept.draw,u]
  have fr (l : Fin n) (hl : l ∈ active G x) (v : Rows n p) : frozen i k z v l = v l := by
    have g := d.moving x H hl
    have a : l ≠ i := ne_of_mem_of_not_mem g fi
    have b : l ≠ k := ne_of_mem_of_not_mem g fk
    simp [frozen,update2,setAt,a,b]
  have sw (v : Rows n p) (α : Index p → ℝ) :
      ∑ l ∈ active G x, poly α (clip n (frozen i k z v l)) =
      ∑ l ∈ active G x, poly α (clip n (v l)) :=
    sum_congr rfl (fun l hl => by rw [fr l hl])
  have a := d.phase_change j s ok
  rw [sw,sw] at a
  exact a

end Cubic
end Osc
end HD44.Six
