import Wild45.Weights
import Wild45.Scatter
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
abbrev iid (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def setAt (i : Fin n) (y : Fin n → E) (w : E) (j : Fin n) := if j=i then w else y j
theorem setAt_meas (i : Fin n) :
    Measurable (fun p : (Fin n → E) × E => setAt i p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases e : j=i
  · simpa only [setAt,e,if_true] using
      (measurable_snd : Measurable (fun p : (Fin n → E) × E => p.2))
  · simp only [setAt,e,if_false]
    exact (measurable_pi_apply j).comp measurable_fst

theorem setAt_mp (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → E) × E => setAt i p.1 p.2)
      ((iid μ n).prod μ) (iid μ n) := by
  refine ⟨setAt_meas i,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let u := fun j => if j=i then Set.univ else s j
  have eq : (fun p : (Fin n → E) × E => setAt i p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi u ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa [setAt] using h i⟩
      by_cases l : j=i
      · simp [u,l]
      · simpa [u,setAt,l] using h j
    · rintro ⟨h,v⟩ j
      by_cases l : j=i
      · subst j;simpa [setAt] using v
      · simpa [u,setAt,l] using h j
  rw [Measure.map_apply (setAt_meas i) (MeasurableSet.univ_pi hs),eq,Measure.prod_prod,
    iid,Measure.pi_pi, ← Finset.prod_erase_mul _ _ (mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => μ (s j)) (mem_univ i)]
  have r : (∏ j ∈ univ.erase i, μ (u j)) = ∏ j ∈ univ.erase i, μ (s j) :=
    prod_congr rfl (fun j hj => by simp [u,(mem_erase.mp hj).1])
  rw [r]
  simp [u]

theorem refresh (i : Fin n) (f : (Fin n → E) → ℝ) (fm : Measurable f)
    (fi : Integrable f (iid μ n)) :
    (∫ y,f y ∂iid μ n) = ∫ y, ∫ w,f (setAt i y w) ∂μ ∂iid μ n := by
  have p := setAt_mp μ i
  have g := (p.integrable_comp fm.aestronglyMeasurable).mpr fi
  have r := integral_map (μ:=(iid μ n).prod μ) p.measurable.aemeasurable fm.aestronglyMeasurable
  rw [p.map_eq] at r
  exact r.trans (integral_prod _ g)

theorem refreshP (i : Fin n) {A : Set (Fin n → E)} (ma : MeasurableSet A) :
    (iid μ n).real A =
      ∫ w,(iid μ n).real {y | setAt i y w ∈ A} ∂μ := by
  have p := setAt_mp μ i
  rw [←p.measureReal_preimage ma.nullMeasurableSet,measureReal_def,
    Measure.prod_apply_symm (p.measurable ma),←integral_toReal
    (measurable_measure_prodMk_right (p.measurable ma)).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

end Wild45
