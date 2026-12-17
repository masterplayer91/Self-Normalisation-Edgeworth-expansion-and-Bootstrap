import HD44.UJoinSplit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general)
open Counts.SparseRank (order)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m h : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {G L A B B₀ J R S M t u : ℝ} {E : Set (Vec p)} {I : Finset (Fin p)}
variable {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}
variable {s r₀ z θ : Vec p}

namespace Join

def sectionSet (D : Set (Rows (h+m) p)) (Y : Rows m p) : Set (Rows h p) :=
  (fun X => Fin.append X Y) ⁻¹' D

/-- Pay for the excluded domain only under the original n-row law. The exceptional
probability on an individual fiber need not be uniformly small. -/
lemma append_average (Q : RowLaw p) {D : Set (Rows (h+m) p)} (md : MeasurableSet D)
    {f : Rows (h+m) p → ℂ} (mf : Measurable f) {K : ℝ}
    (an : 0 ≤ A) (bound : ∀ X ∈ D, ‖f X‖ ≤ A)
    (fiber : ∀ Y : Rows m p,
      ‖∫ X in sectionSet D Y, f (Fin.append X Y) ∂sample Q h‖ ≤
        B + K * (sample Q h).real (sectionSet D Y)ᶜ) :
    ‖∫ Z in D, f Z ∂sample Q (h+m)‖ ≤ B + K * (sample Q (h+m)).real Dᶜ := by
  let g := D.indicator f
  let b := Dᶜ.indicator (fun _ => K)
  let a := fun z : Rows m p × Rows h p => Fin.append z.2 z.1
  have mp := append_mp Q m h
  have gm : Measurable g := mf.indicator md
  have bm : Measurable b := measurable_const.indicator md.compl
  have ig : Integrable g (sample Q (h+m)) := by
    refine (integrable_const A).mono' gm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    by_cases e : X ∈ D
    · simpa [g,e] using bound X e
    · simpa [g,e] using an
  have ib : Integrable b (sample Q (h+m)) := (integrable_const K).indicator md.compl
  have iga := (mp.integrable_comp ig.aestronglyMeasurable).mpr ig
  have iba := (mp.integrable_comp ib.aestronglyMeasurable).mpr ib
  have gmap := integral_map (μ:=(sample Q m).prod (sample Q h))
    mp.measurable.aemeasurable gm.aestronglyMeasurable
  have bmap := integral_map (μ:=(sample Q m).prod (sample Q h))
    mp.measurable.aemeasurable bm.aestronglyMeasurable
  change Integrable (fun z => g (a z)) ((sample Q m).prod (sample Q h)) at iga
  change Integrable (fun z => b (a z)) ((sample Q m).prod (sample Q h)) at iba
  rw [mp.map_eq,integral_prod _ iga] at gmap
  rw [mp.map_eq,integral_prod _ iba] at bmap
  rw [←integral_indicator md,show D.indicator f = g by rfl,gmap]
  apply (norm_integral_le_of_norm_le ((integrable_const B).add iba.integral_prod_left) ?_).trans
  · rw [integral_add' (integrable_const B) iba.integral_prod_left]
    change _ + (∫ y,∫ x,b (Fin.append x y) ∂sample Q h ∂sample Q m) ≤ _
    rw [←bmap]
    simp [b,integral_indicator md.compl,setIntegral_const,mul_comm K]
  refine ae_of_all _ fun Y => ?_
  have sec : MeasurableSet (sectionSet D Y) :=
    (mp.measurable.comp (measurable_const.prodMk measurable_id)) md
  have eg : (fun X => g (Fin.append X Y)) =
      (sectionSet D Y).indicator (fun X => f (Fin.append X Y)) := rfl
  have eb : (fun X => b (Fin.append X Y)) =
      (sectionSet D Y)ᶜ.indicator (fun _ => K) := rfl
  change ‖∫ X,g (Fin.append X Y) ∂sample Q h‖ ≤ B + ∫ X,b (Fin.append X Y) ∂sample Q h
  rw [eg,eb,integral_indicator sec,integral_indicator sec.compl,setIntegral_const,
    smul_eq_mul,mul_comm _ K]
  exact fiber Y

end Join

end HD44.Six.Osc.Retain
