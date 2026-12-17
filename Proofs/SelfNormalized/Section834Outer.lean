import SelfNormalized.Section834Rule
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [NeZero p] {η a b s f u e T : ℝ} {ν : ProbabilityMeasure ℝ}

theorem again_mono (ν : ProbabilityMeasure ℝ) (x : Rows n p) (ep : 0 < η) :
    MonotoneOn (again ν x) (Set.Icc (η/2) (1-η/2)) := by
  intro l hl h hh le
  have lp : 0 < l := (half_pos ep).trans_le hl.1
  have hu : h ≤ 1 := hh.2.trans (by linarith)
  change (sample ν n).real {w | maximum .upper (draw x w) ≤ cutoff (wild ν) .upper (draw x w) l} ≤
    (sample ν n).real {w | maximum .upper (draw x w) ≤ cutoff (wild ν) .upper (draw x w) h}
  refine measureReal_mono ?_
  intro w hw
  exact le_trans hw (csInf_le_csInf (cuts ν (draw x w) lp (le.trans hu)).2
    (cuts ν (draw x w) (lp.trans_le le) hu).1 (fun _ z => le.trans z))

def moved (x : Rows n p) (f : ℝ) (N : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) :=
  maximum .upper (draw x w)+N w/f

/-- On the first multiplier sample, evaluate the refitted CDF only
at two local thresholds. No inversion of a differentiable law is used. -/
theorem outer_compare (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (N : (Fin n → ℝ) → ℝ) (E : Set (Fin n → ℝ))
    (bp : 0 < b) (bu : b ≤ 1)
    (bad : (sample ν n).real E ≤ e)
    (below : ∀ w ∉ E, first ν (draw x w) (s+(b-u-2*e-N w)/f) < b)
    (above : ∀ w ∉ E, b ≤ first ν (draw x w) (s+(b-u+2*e-N w)/f))
    (lo : b-2*e+T-e ≤ (sample ν n).real {w | moved x f N w ≤ s+(b-u-2*e)/f})
    (hi : (sample ν n).real {w | moved x f N w ≤ s+(b-u+2*e)/f} ≤ b+2*e+T+e) :
    |again ν x b - (b+T)| ≤ 4*e := by
  let H := {w | maximum .upper (draw x w) ≤ cutoff (wild ν) .upper (draw x w) b}
  have l : {w | moved x f N w ≤ s+(b-u-2*e)/f} ⊆ H ∪ E := by
    intro w h
    by_cases ew : w ∈ E
    · exact Or.inr ew
    left
    change maximum .upper (draw x w)+N w/f ≤ s+(b-u-2*e)/f at h
    apply le_csInf (cuts ν (draw x w) bp bu).1
    intro q hq
    change b ≤ first ν (draw x w) q at hq
    have g : s+(b-u-2*e-N w)/f ≤ q :=
      le_of_not_gt fun z => (not_lt.mpr (hq.trans (first_mono ν (draw x w) z.le))) (below w ew)
    rw [sub_div] at g
    linarith only [h,g]
  have r : H ⊆ {w | moved x f N w ≤ s+(b-u+2*e)/f} ∪ E := by
    intro w h
    by_cases ew : w ∈ E
    · exact Or.inr ew
    left
    have k : maximum .upper (draw x w) ≤ s+(b-u+2*e-N w)/f :=
      le_trans h (csInf_le (cuts ν (draw x w) bp bu).2 (above w ew))
    change maximum .upper (draw x w)+N w/f ≤ s+(b-u+2*e)/f
    rw [sub_div] at k
    linarith only [k]
  have ll := lo.trans ((measureReal_mono (μ:=sample ν n) l).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl bad)))
  have rr := (measureReal_mono (μ:=sample ν n) r).trans
    ((measureReal_union_le ..).trans (add_le_add hi bad))
  change |(sample ν n).real H - (b+T)| ≤ _
  exact abs_le.mpr ⟨by linarith only [ll],by linarith only [rr]⟩

#print axioms outer_compare
end OrdinaryWildThreeHalves.Calibration.Endpoints
