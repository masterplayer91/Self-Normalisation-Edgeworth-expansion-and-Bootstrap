import HD44.PopRetEnvelope
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


/-- Integrate the price of dropping a chart before taking a supremum over
frozen coordinates. The complement of the chart is paid under the original
product law, with no per-configuration conditional tail estimate. -/
theorem chart_average {D B : Set Ω} {f : Ω → ℂ} {R : Measure Ω} [IsProbabilityMeasure R]
    {a : Ω → Ω → Ω} (mp : MeasurePreserving (fun z => a z.1 z.2) (Q.prod R) Q)
    (md : MeasurableSet D) (mb : MeasurableSet B) (mf : Measurable f)
    (kn : 0 ≤ K) (en : 0 ≤ u)
    (ch : ∀ x ∈ D, ‖f x‖ ≤ K)
    (reg : ∀ x ∉ B, (∀ᵐ y ∂R, ‖f (a x y)‖ ≤ K) ∧ ‖∫ y,f (a x y) ∂R‖ ≤ u) :
    ‖∫ x in D,f x ∂Q‖ ≤ u + K*Q.real B + K*Q.real Dᶜ := by
  let g := D.indicator f
  let h := Dᶜ.indicator (fun _ => (K:ℝ))
  let b := B.indicator (fun _ => (K:ℝ))
  have gm : Measurable g := mf.indicator md
  have gb (x) : ‖g x‖ ≤ K := by
    by_cases hx : x ∈ D
    · rw [show g x = f x from Set.indicator_of_mem hx f];exact ch x hx
    · simpa [g,hx] using kn
  have ig : Integrable g Q :=
    (integrable_const K).mono' gm.aestronglyMeasurable (ae_of_all _ gb)
  have ih : Integrable h Q := (integrable_const _).indicator md.compl
  have ib : Integrable b Q := (integrable_const _).indicator mb
  have iga := (mp.integrable_comp ig.aestronglyMeasurable).mpr ig
  have iha := (mp.integrable_comp ih.aestronglyMeasurable).mpr ih
  have gmap := integral_map (μ:=Q.prod R) mp.measurable.aemeasurable gm.aestronglyMeasurable
  have hmap := integral_map (μ:=Q.prod R) mp.measurable.aemeasurable
    (show Measurable h from measurable_const.indicator md.compl).aestronglyMeasurable
  change Integrable (fun z : Ω × Ω => g (a z.1 z.2)) (Q.prod R) at iga
  change Integrable (fun z : Ω × Ω => h (a z.1 z.2)) (Q.prod R) at iha
  rw [mp.map_eq,integral_prod _ iga] at gmap
  rw [mp.map_eq,integral_prod _ iha] at hmap
  rw [←integral_indicator md,show D.indicator f = g by rfl,gmap]
  apply (norm_integral_le_of_norm_le
    (((integrable_const u).add ib).add iha.integral_prod_left) ?_).trans
  · rw [integral_add' ((integrable_const u).add ib) iha.integral_prod_left,
      integral_add' (integrable_const u) ib]
    change _ + (∫ x,∫ y,h (a x y) ∂R ∂Q) ≤ _
    rw [←hmap]
    simp [b,h,integral_indicator mb,integral_indicator md.compl,setIntegral_const,mul_comm K]
  filter_upwards [iha.prod_right_ae] with x ix
  change Integrable (fun y => h (a x y)) R at ix
  change ‖∫ y,g (a x y) ∂R‖ ≤ u + b x + ∫ y,h (a x y) ∂R
  have pos (z) : 0 ≤ h z := Set.indicator_nonneg (fun _ _ => kn) _
  have hn : 0 ≤ ∫ y,h (a x y) ∂R := integral_nonneg (fun y => pos (a x y))
  by_cases hx : x ∈ B
  · have v := norm_integral_le_of_norm_le (μ:=R) (f:=fun y => g (a x y))
      (integrable_const K) (ae_of_all _ fun y => gb (a x y))
    rw [show b x = K from Set.indicator_of_mem hx _]
    simpa using v.trans (show (∫ _ : Ω,K ∂R) ≤ u+K+∫ y,h (a x y) ∂R by
      simpa using (by linarith : K ≤ u+K+∫ y,h (a x y) ∂R))
  obtain ⟨ub,decay⟩ := reg x hx
  rw [show b x = 0 from Set.indicator_of_not_mem hx _,add_zero]
  have am : Measurable (fun y => f (a x y)) :=
    mf.comp (mp.measurable.comp (measurable_const.prodMk measurable_id))
  have fi : Integrable (fun y => f (a x y)) R :=
    (integrable_const K).mono' am.aestronglyMeasurable ub
  have e : (fun y => g (a x y)) = (fun y => f (a x y)) -
      (fun y => Dᶜ.indicator f (a x y)) := by
    funext y
    by_cases v : a x y ∈ D <;> simp [g,v]
  have ci : Integrable (fun y => Dᶜ.indicator f (a x y)) R :=
    (integrable_const K).mono' ((mf.indicator md.compl).comp
      (mp.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (by filter_upwards [ub] with y hy
          by_cases v : a x y ∈ D <;> simp [v,hy,kn])
  rw [e,integral_sub' fi ci]
  apply (norm_sub_le ..).trans
  apply add_le_add decay
  refine norm_integral_le_of_norm_le ix ?_
  filter_upwards [ub] with y hy
  by_cases v : a x y ∈ D <;> simp [h,v,hy]

end Osc.Retain
end HD44.Six
