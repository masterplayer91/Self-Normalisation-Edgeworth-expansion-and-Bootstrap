import Wild45.Quant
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
variable (T : Target)

theorem fixed_inner (m : Weight ν) (s u : ℝ) (hp : 0 < base T t) :
    Tendsto (fun p => (sample ν p.n).real {w | maximum T (draw s p w).X ≤
      cutoff (wild ν) T (draw s p w).X (base T t)}) (near u) (𝓝 (H T ν (s*u) t)) := by
  have c : Continuous (F T (s*u)) := (Fcont T).comp (continuous_const.prodMk continuous_id)
  refine moving (draws ν Design.n) _
    (fun p w => maximum T (draw s p w).X)
    (fun p w => cutoff (wild ν) T (draw s p w).X (base T t)) (F T (s*u))
    (t:=Q T ν (s*u) t) c.continuousAt ?_
    ((direct_limit T m (s*u) hp).comp (drawn m u s)) (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [valid_near (valid_Q T m (s*u) hp)] with y hy
  exact fixed T m s u hy

theorem again_limit (m : Weight ν) (u : ℝ) (hp : 0 < base T t) (hu : base T t < 1) :
    Tendsto (fun p => againT T ν p.X (base T t)) (near u) (𝓝 (K T ν u t)) := by
  let E := fun n => {x : Rows n 1 | maximum T x ≤ cutoff (wild ν) T x (base T t)}
  have me (n) : MeasurableSet (E n) :=
    measurableSet_le (measurable_maximum T)
      (cutoff_meas T ν (measurable_const (a:=base T t)) (fun _ => hp) (fun _ => hu.le))
  exact (lift_event ν u E me (fun s => H T ν (s*u) t)
    (fun s => fixed_inner T m s u hp)).comp (recentered u)

theorem calibration_limit (m : Weight ν) (ep : 0 < η)
    (ht : base T t ∈ Set.Ioo (η/2) (1-η/2)) (eq : K T ν u t = a) :
    Tendsto (fun p : Design => calibratedLevel (wild ν) T p.X η a) (near u)
      (𝓝 (base T t)) := by
  have nbh : ∀ᶠ y in 𝓝 t, base T y ∈ Set.Ioo (η/2) (1-η/2) :=
    ((base_cont T).tendsto _).eventually (isOpen_Ioo.mem_nhds ht)
  refine bracket_limit (t:=t) _ (fun p y => againT T ν p.X (base T y)) (fun _ => a)
    (K T ν u) (base T) (base_cont T) (Kmono T m u) (by rw [eq];exact tendsto_const_nhds) ?_
  filter_upwards [nbh] with y hy
  refine ⟨again_limit T m u ((half_pos ep).trans hy.1) (hy.2.trans (by linarith)),?_⟩
  filter_upwards [nbh] with z hz
  exact fun p => level_bracket ν T p.X ep (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hz)

theorem double_limit (m : Weight ν) (ep : 0 < η)
    (ht : base T t ∈ Set.Ioo (η/2) (1-η/2)) (eq : K T ν u t = a) :
    Tendsto (fun p => critical (.doubleFit T ν) η a p.X) (near u)
      (𝓝 (limitCritical (.doubleFit T ν) η u a)) := by
  have hp := (half_pos ep).trans ht.1
  rw [limitCritical,limit_level_eq T m ep (Set.Ioo_subset_Icc_self ht) eq,limitQ T m u hp]
  exact cutoff_limit T m u hp (calibration_limit T m ep ht eq)
end Design

end Wild45
