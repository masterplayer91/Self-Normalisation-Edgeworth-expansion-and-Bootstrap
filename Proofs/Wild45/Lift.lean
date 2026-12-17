import Wild45.DrawLimit
import Wild45.Brackets
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design
theorem lift_event (ν : ProbabilityMeasure ℝ) (u : ℝ)
    (E : ∀ n, Set (Rows n 1)) (me : ∀ n,MeasurableSet (E n)) (g : ℝ → ℝ)
    (h : ∀ s, Tendsto (fun p => (sample ν p.n).real {w | (draw s p w).X ∈ E p.n})
      (near u) (𝓝 (g s))) :
    Tendsto (fun p => (sample ν p.n).real {w | weighted p.X w ∈ E p.n})
      (near u) (𝓝 (∫ s,g s ∂(ν:Measure ℝ))) := by
  let A := fun p : Design => {w | weighted p.X w ∈ E p.n}
  have ma (p : Design) : MeasurableSet (A p) :=
    (show Measurable (fun w : Fin p.n → ℝ => weighted p.X w) by unfold weighted;fun_prop) (me p.n)
  let f := fun (p : Design) (s : ℝ) =>
    (sample ν p.n).real {w | (draw s p w).X ∈ E p.n}
  have r : Tendsto (fun p => ∫ s,f p s ∂(ν:Measure ℝ)) (near u)
      (𝓝 (∫ s,g s ∂(ν:Measure ℝ))) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1,?_⟩ (ae_of_all _ h)
    · apply Eventually.of_forall;intro p
      exact (measurable_measure_prodMk_right (μ:=sample ν p.n)
        ((setAt_meas p.i) (ma p))).ennreal_toReal.aestronglyMeasurable
    · apply Eventually.of_forall;intro p
      apply ae_of_all;intro s
      rw [Real.norm_of_nonneg (show 0 ≤ f p s from measureReal_nonneg)]
      exact measureReal_le_one
  refine r.congr (fun p => ?_)
  exact (refreshP (ν:Measure ℝ) p.i (ma p)).symm

def rawCDF (ν : ProbabilityMeasure ℝ) (T : Target) (p : Design) (t : ℝ) :=
  (sample ν p.n).real {w | maximum T (weighted p.X w) ≤ t}

theorem raw_limit (T : Target) (m : Weight ν) (u : ℝ) (ht : valid T t) :
    Tendsto (fun p => rawCDF ν T p t) (near u) (𝓝 (C T ν u t)) :=
  lift_event ν u (fun n => {x : Rows n 1 | maximum T x ≤ t})
    (fun _ => measurableSet_le (measurable_maximum T) measurable_const)
    (fun s => F T (s*u) t) (fun s => fixed T m s u ht)

theorem first_limit (T : Target) (m : Weight ν) (u : ℝ) (ht : valid T t) :
    Tendsto (fun p => firstT T ν p.X t) (near u) (𝓝 (C T ν u t)) :=
  (raw_limit T m u ht).comp (recentered u)
end Design

end Wild45
