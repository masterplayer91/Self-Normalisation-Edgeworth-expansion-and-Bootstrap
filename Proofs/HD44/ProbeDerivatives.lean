import HD44.MixedSteps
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

open Steps
variable [NeZero p] [NeZero m] [NeZero n] {q η T α : ℝ}

def v₁ (p : ℕ) : Inputs p := (0,1,0)
def v₂ (p : ℕ) : Inputs p := (0,0,1)

def d4 (n : ℕ) (q α : ℝ) (D : Rows m p) (x : Vec p) (I : Finset (Fin p)) :=
  jet [v₁ p,v₁ p,v₁ p,v₁ p] (liftedProbe n q α D I) ((x,0),0,0) / 24

def d33 (n : ℕ) (q α : ℝ) (D : Rows m p) (x y : Vec p) (I : Finset (Fin p)) :=
  jet (pair3 (v₁ p) (v₂ p)) (liftedProbe n q α D I) ((x,y),0,0) / 144

namespace Central
variable (h : Central n D q η T α)
include h

theorem fourth_tendsto (x : Vec p) (hi : I.card ≤ order n p) :
    Tendsto (fun k => delta4 (fun s => probe n q α D x 0 s 0 I) (mesh k)) atTop
      (𝓝 (d4 n q α D x I)) := by
  have e := four_limit (h.smooth_probe hi (x,0)) (v₁ p)
  unfold d4
  have eq (s : ℝ) : (((x,(0:Vec p)),(0:ℝ),(0:ℝ)) + s • v₁ p) = ((x,0),s,0) := by
    ext <;> simp [v₁]
  simp only [eq] at e
  exact e

theorem paired_tendsto (x y : Vec p) (hi : I.card ≤ order n p) :
    Tendsto (fun k => delta33 (fun s t => probe n q α D x y s t I) (mesh k)) atTop
      (𝓝 (d33 n q α D x y I)) := by
  have e := mixed_limit (h.smooth_probe hi (x,y)) (v₁ p) (v₂ p)
  have eq (s t : ℝ) : (((x,y),(0:ℝ),(0:ℝ)) + s • v₁ p + t • v₂ p) = ((x,y),s,t) := by
    ext <;> simp [v₁,v₂]
  simp only [eq] at e
  exact e

theorem fourth_eq (x : Vec p) : fourth n q α D x = truncateAt n (d4 n q α D x) :=
  activeLimit_spec fun _ hi => h.fourth_tendsto x hi

theorem paired_eq (x y : Vec p) : pairedThird n q α D x y = truncateAt n (d33 n q α D x y) :=
  activeLimit_spec fun _ hi => h.paired_tendsto x y hi

theorem fourth_cont (I : Finset (Fin p)) : Continuous (fun x => fourth n q α D x I) := by
  simp only [h.fourth_eq,truncateAt]
  split
  next hi =>
    rw [continuous_iff_continuousAt]
    intro x
    have e := smooth_jet (h.smooth_probe hi (x,0)) [v₁ p,v₁ p,v₁ p,v₁ p]
    have f : Continuous (fun y : Vec p => ((y,(0:Vec p)),(0:ℝ),(0:ℝ))) := by fun_prop
    exact (e.continuousAt.comp (f := fun y : Vec p => ((y,(0:Vec p)),(0:ℝ),(0:ℝ))) (f.continuousAt (x := x))).div_const _
  exact continuous_const

theorem paired_cont (I : Finset (Fin p)) :
    Continuous (fun z : Params p => pairedThird n q α D z.1 z.2 I) := by
  simp only [h.paired_eq,truncateAt]
  split
  next hi =>
    rw [continuous_iff_continuousAt]
    intro x
    have e := smooth_jet (h.smooth_probe hi x) (pair3 (v₁ p) (v₂ p))
    have f : Continuous (fun z : Params p => (z,(0:ℝ),(0:ℝ))) := by fun_prop
    exact (e.continuousAt.comp (f := fun z : Params p => (z,(0:ℝ),(0:ℝ))) (f.continuousAt (x := x))).div_const _
  exact continuous_const

end Central

end Tilt

end HD44.Six.Counts.SparseRank
