import DoubleDrawRetained
import DoubleDrawLimits

/-! Joint exceptional probabilities for the empirical prepivot in Theorem 3.7(i).
The same three exceptional sets control both levels of resampling. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

attribute [local instance] drawInst

def collisionEvent (n : ℕ) : Set (Two (recordSpace n) n) :=
  ({z : recordSpace n | ¬ single z.1} ×ˢ (univ : Set (Pick n))) ×ˢ (univ : Set (Pick n))

def failures (n : ℕ) := (allNoise n (width n))ᶜ ∪ collisionEvent n ∪ many n

lemma failures_probability (hn : 0<n) (h0 : 0 ≤ RareColumns.cellRate n)
    (h1 : RareColumns.cellRate n ≤ 1) (ht : 1 ≤ width n)
    (hs : scale n (width n)*(1+(10*width n)^2) ≤ 1/16) :
    (joint2 n).real (failures n) ≤ exceptionPrice n := by
  letI : IsProbabilityMeasure (original n) := sample_prob h0 h1
  have hc : (joint2 n).real (collisionEvent n) ≤ collisionPrice n := by
    simp only [collisionEvent,joint2,two,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    exact collision_prob h0 h1
  refine (measureReal_union_le _ _).trans (add_le_add ?_ (many_prob hn))
  exact (measureReal_union_le _ _).trans (add_le_add (noise_tail hn h0 h1 ht hs) hc)

lemma outer_sub (H : RangeOK n (width n) (PolynomialScales.t n) (PolynomialScales.A n)) :
    outerException n ×ˢ (univ : Set (Pick n)) ⊆ failures n := by
  rintro ⟨⟨z,f⟩,g⟩ ⟨⟨_,miss,low⟩,_⟩
  by_contra h
  have clean : ∀ j, Clean (width n) (z.2 j) f g := by
    by_contra hh
    exact h (Or.inl (Or.inl hh))
  have one : single z.1 := by
    by_contra hh
    exact h (Or.inl (Or.inr ⟨⟨hh,mem_univ _⟩,mem_univ _⟩))
  exact not_le_of_gt (drop_big n H z f g clean one miss) low

lemma inner_sub (H : RangeOK n (width n) (PolynomialScales.t n) (PolynomialScales.A n)) :
    innerException n ⊆ failures n := by
  rintro ⟨⟨z,f⟩,g⟩ ⟨few,kept,high⟩
  by_contra h
  have clean : ∀ j, Clean (width n) (z.2 j) f g := by
    by_contra hh
    exact h (Or.inl (Or.inl hh))
  have cc := count_ok (marked z) f g (width n) (fun hh => h (Or.inr ⟨few,hh⟩))
  exact not_le_of_gt high (keep_small n H z f g clean cc.1 cc.2 kept)

lemma cost_bounds : ∀ᶠ n in atTop,
    outerCost n ≤ ENNReal.ofReal (exceptionPrice n) / ENNReal.ofReal (radius n) ∧
    innerCost n ≤ ENNReal.ofReal (exceptionPrice n) / ENNReal.ofReal (radius n) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,hg.eventually_ge_atTop 1,eventual_range] with n hn hl H
  obtain ⟨h0,h1,-⟩ := RareColumns.rate_constraints (by exact_mod_cast hn) hl
  letI : IsProbabilityMeasure (original n) := sample_prob h0 h1
  have h : joint2 n (failures n) ≤ ENNReal.ofReal (exceptionPrice n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (failures_probability H.1.hn h0 h1 H.1.ht H.2)
  have a := (measure_mono (μ:=joint2 n) (outer_sub H.1)).trans h
  have b := (measure_mono (μ:=joint2 n) (inner_sub H.1)).trans h
  simp only [joint2,two,Measure.prod_prod,measure_univ,mul_one] at a
  exact ⟨ENNReal.div_le_div_right a _,ENNReal.div_le_div_right b _⟩

theorem outerCost_vanish : Tendsto outerCost atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds exception_decay (Eventually.of_forall (fun _ => zero_le _))
    (cost_bounds.mono fun _ h => h.1)

theorem innerCost_vanish : Tendsto innerCost atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds exception_decay (Eventually.of_forall (fun _ => zero_le _))
    (cost_bounds.mono fun _ h => h.2)

/-- Prepivoted absolute maximum in the polynomial-dimensional construction. -/
theorem polynomial {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) : Fails original target η :=
  polynomial_of_two_bounds ep eh outerCost_vanish innerCost_vanish

end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.outerCost_vanish
#print axioms SelfNormalized.PrepivotFailure.innerCost_vanish
#print axioms SelfNormalized.PrepivotFailure.polynomial
