import SelfNormalized.Section817CalLocal
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) {a r t : ℝ}

/-- The two applications use f = R and f = −R. The weak population rank is
super-uniform in both directions, even when the observed samples have ties. -/
def position (x : Ω) := μ.real {y | f y ≤ f x}

theorem position_meas (fm : Measurable f) : Measurable (position μ f) := by
  exact (measurable_measure_prodMk_left (ν := μ)
    (measurableSet_le (fm.comp measurable_snd) (fm.comp measurable_fst))).ennreal_toReal

theorem position_mono {x y : Ω} (le : f x ≤ f y) :
    position μ f x ≤ position μ f y :=
  measureReal_mono (fun _ hx => le_trans hx le)

theorem position_bound (bounded : ∀ x, f x ≤ 1) (an : 0 ≤ a) :
    μ.real {x | position μ f x ≤ a} ≤ a := by
  let S := {x | position μ f x ≤ a}
  change μ.real S ≤ a
  by_cases ne : S.Nonempty
  · let u := sSup (f '' S)
    have upper : BddAbove (f '' S) :=
      ⟨1,fun _ ⟨x,_,eqn⟩ => eqn ▸ bounded x⟩
    have le (x) (hx : x ∈ S) : f x ≤ u := le_csSup upper (mem_image_of_mem f hx)
    by_cases atTop : ∃ x ∈ S, f x = u
    · obtain ⟨x,hx,e⟩ := atTop
      exact le_trans (measureReal_mono (s₂:={y | f y ≤ f x})
        (fun y hy => (le y hy).trans_eq e.symm)) hx
    · have sub : S ⊆ {y | f y < u} :=
        fun x hx => lt_of_le_of_ne (le x hx) (fun e => atTop ⟨x,hx,e⟩)
      by_contra! gt
      obtain ⟨b,bl,bg⟩ := rank_left μ f (gt.trans_le (measureReal_mono sub))
      have ub : u ≤ b := by
        refine csSup_le (ne.image f) ?_
        rintro _ ⟨x,hx,rfl⟩
        by_contra! lt
        exact (not_le_of_gt bg) ((measureReal_mono (s₂:={y | f y ≤ f x})
          (fun _ hy => le_trans hy lt.le)).trans hx)
      exact (not_le_of_gt bl) ub
  · rw [Set.not_nonempty_iff_eq_empty.mp ne,measureReal_empty]
    exact an

/-- Rank-local weight. The denominator is made positive before taking the
inverse. Near a target level its scale is r⁻². -/
def kernel (a r t : ℝ) := (r^2+(t-a)^2)⁻¹

theorem kernel_nn : 0 ≤ kernel a r t := by unfold kernel;positivity

theorem kernel_le (rp : 0 < r) : kernel a r t ≤ (r^2)⁻¹ := by
  exact one_div_le_one_div_of_le (by positivity : 0 < r^2)
    (le_add_of_nonneg_right (sq_nonneg (t-a))) |>.trans_eq (one_div _)
    |> fun g => (one_div (r^2+(t-a)^2)).symm.le.trans g

theorem kernel_ge {q : ℝ} (rp : 0 < r) (hi : a+r < t) (bad : q ≤ a) :
    1 ≤ 2*(kernel a r t*(t-q)^2) := by
  rw [kernel,←div_eq_inv_mul,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have l : 0 < t-a := by linarith
  have sr := pow_le_pow_left₀ rp.le (by linarith : r ≤ t-a) 2
  have su := pow_le_pow_left₀ l.le (by linarith : t-a ≤ t-q) 2
  linarith

def cost (g : Ω → ℝ) (a r : ℝ) :=
  ∫ x, kernel a r (position μ f x)*(position μ f x-g x)^2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem cost_nn (g : Ω → ℝ) (a r : ℝ) :
    0 ≤ cost μ f g a r :=
  integral_nonneg (fun _ => mul_nonneg kernel_nn (sq_nonneg _))

theorem cost_int (fm : Measurable f) {g : Ω → ℝ} (gm : Measurable g)
    (range : ∀ x,g x ∈ Icc (0:ℝ) 1) (rp : 0 < r) (a : ℝ) :
    Integrable (fun x => kernel a r (position μ f x)*(position μ f x-g x)^2) μ := by
  have pm := position_meas μ f fm
  refine (integrable_const ((r^2)⁻¹)).mono' (by apply Measurable.aestronglyMeasurable; unfold kernel;fun_prop) ?_
  filter_upwards with x
  have pn : 0 ≤ position μ f x := measureReal_nonneg
  have pt : position μ f x ≤ 1 := measureReal_le_one
  have e : (position μ f x-g x)^2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(range x).2],by linarith [(range x).1]⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg kernel_nn (sq_nonneg _))]
  exact (mul_le_of_le_one_right kernel_nn e).trans (kernel_le rp)

/-- A distributional reduction, allowing atoms in both experiments.
No regularity of the population rank distribution is assumed. -/
theorem rank_price (fm : Measurable f) (bounded : ∀ x, f x ≤ 1)
    {g : Ω → ℝ} (gm : Measurable g) (range : ∀ x,g x ∈ Icc (0:ℝ) 1)
    {S : Set Ω} (sm : MeasurableSet S) (rp : 0 < r) (an : 0 ≤ a)
    (pass : ∀ x ∈ S, a + r < position μ f x → g x ≤ a) :
    μ.real S ≤ a + r + 2 * cost μ f g a r := by
  let E := {x | position μ f x ≤ a+r}
  let O := S \ E
  have em : MeasurableSet E := measurableSet_le (position_meas μ f fm) measurable_const
  have om : MeasurableSet O := sm.diff em
  have union : μ.real S ≤ μ.real E + μ.real O :=
    (measureReal_mono (s₂:=E∪O) (fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩)).trans
      (measureReal_union_le ..)
  apply le_trans union
  apply add_le_add (position_bound μ f bounded (add_nonneg an rp.le))
  have bound : (∫ x, O.indicator (fun _ => (1:ℝ)) x ∂μ) ≤
      ∫ x, 2 * (kernel a r (position μ f x)*(position μ f x-g x)^2) ∂μ := by
    apply integral_mono ((integrable_const _).indicator om)
      ((cost_int μ f fm gm range rp a).const_mul 2)
    intro x
    by_cases o : x ∈ O
    · rw [indicator_of_mem o]
      have gt : a+r < position μ f x := lt_of_not_ge o.2
      exact kernel_ge rp gt (pass x o.1 gt)
    · rw [indicator_of_not_mem o]
      exact mul_nonneg (by norm_num) (mul_nonneg kernel_nn (sq_nonneg _))
  rw [integral_indicator om,setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at bound
  exact bound

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
