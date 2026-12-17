import CurveModel
/-! Measurability of the Taylor coefficients is derived, including at t=0,
where the path is evaluated at arbitrarily large original observations. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set ProbabilityTheory
open scoped BigOperators Topology

variable {p : ℕ}

theorem measurable_curve (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)}
    (hb : MeasurableSet B) (t : ℝ) : Measurable (fun x => rowCurve A B x t) := by
  let a := t/√(1-t^2)
  let F := fun z : Vec p × Vec p => fun j =>
    ((∑ k,A j k * z.2 k)+a*z.1 j) / √(1+(a*z.1 j)^2)
  have mf : Measurable F := by unfold F; fun_prop
  exact (measurable_measure_prodMk_left (ν:=Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    (mf hb)).ennreal_toReal

theorem measurable_window (p : ℕ) (t : ℝ) : MeasurableSet {x : Vec p | t ∈ window x} := by
  have c : Continuous (fun x : Vec p => |t| * size x) := by unfold size; fun_prop
  by_cases h : |t| < 3/4
  · simp only [window,Set.mem_setOf_eq,h,true_and]
    exact measurableSet_lt c.measurable measurable_const
  · simp [window,h]

def localJet (F : Vec p → ℝ → ℝ) (r : ℕ) (t : ℝ) :=
  {x : Vec p | t ∈ window x}.indicator (fun x => iteratedDeriv r (F x) t)

theorem localJet_measurable (F : Vec p → ℝ → ℝ) (mf : ∀ t, Measurable (fun x => F x t))
    (jet : ∀ r : ℕ, ∀ x, ∀ t ∈ window x,
      HasDerivAt (iteratedDeriv r (F x)) (iteratedDeriv (r+1) (F x) t) t)
    (r : ℕ) (t : ℝ) : Measurable (localJet F r t) := by
  induction r generalizing t with
  | zero =>
    unfold localJet; rw [show (fun x => iteratedDeriv 0 (F x) t) = (fun x => F x t) by simp]
    exact (mf t).indicator (measurable_window p t)
  | succ r ih =>
    let S := {x : Vec p | t ∈ window x}
    let D := fun u : ℝ => S.indicator fun x => u⁻¹ • (localJet F r (t+u) x - localJet F r t x)
    have md (u : ℝ) : Measurable (D u) :=
      (measurable_const.smul ((ih (t+u)).sub (ih t))).indicator (measurable_window p t)
    apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) md
    apply tendsto_pi_nhds.mpr
    intro x
    by_cases h : x ∈ S
    · have evt : ∀ᶠ u : ℝ in 𝓝[>] 0, t+u ∈ window x := by
        have lim : Tendsto (fun u : ℝ => t+u) (𝓝[>] 0) (𝓝 t) := by
          have co : Continuous (fun u : ℝ => t+u) := by fun_prop
          simpa only [add_zero] using (co.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
        exact lim.eventually ((window_open x).mem_nhds h)
      have eq : localJet F (r+1) t x = iteratedDeriv (r+1) (F x) t :=
        Set.indicator_of_mem h _
      rw [eq]
      apply (jet r x t h).tendsto_slope_zero_right.congr'
      filter_upwards [evt] with u hu
      dsimp only [D, localJet, S]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        Set.indicator_of_mem (show x ∈ {x | t+u ∈ window x} from hu)]
    · have eq : localJet F (r+1) t x = 0 := Set.indicator_of_not_mem h _
      rw [eq]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun u => (Set.indicator_of_not_mem h _).symm

theorem measurable_at_zero (F : Vec p → ℝ → ℝ) (mf : ∀ t, Measurable (fun x => F x t))
    (jet : ∀ r : ℕ, ∀ x, ∀ t ∈ window x,
      HasDerivAt (iteratedDeriv r (F x)) (iteratedDeriv (r+1) (F x) t) t)
    (r : ℕ) : Measurable (fun x => iteratedDeriv r (F x) 0) := by
  have eq : (fun x => iteratedDeriv r (F x) 0) = localJet F r 0 := by
    funext x
    unfold localJet
    rw [Set.indicator_of_mem (show x ∈ {x | (0:ℝ) ∈ window x} from window_zero x)]
  rw [eq]
  exact localJet_measurable F mf jet r 0

end SelfNormalized.FixedEndpoint.Curve
