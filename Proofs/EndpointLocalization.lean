import EndpointEnergy

/-! Localizing all denominator arguments before estimating the s-fold difference.
The cap is free on [0,1/2) and must be exactly sqrt above that range. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology

theorem energy_eq {n p : ℕ} (i : ℕ) (j : Fin p) (x : Rows n p) :
    columnEnergy i j x = (∑ k : Fin n, if k.val < i then (x k j)^2 else 0) + ((n-i:ℕ):ℝ) := by
  have cnt : (∑ k : Fin n, if k.val < i then (0:ℝ) else 1) = ((n-i:ℕ):ℝ) := by
    by_cases h : i < n
    · let l : Fin n := ⟨i,h⟩
      have eq (k : Fin n) : (if k.val < i then (0:ℝ) else 1) = if l ≤ k then 1 else 0 := by
        change _ = if i ≤ k.val then 1 else 0
        split_ifs <;> first | rfl | omega
      simp_rw [eq]
      rw [← sum_filter, show (univ.filter fun k => l ≤ k) = Ici l by ext; simp,
        sum_const, Fin.card_Ici]
      simp [l]
    · have hi (k : Fin n) : k.val < i := by omega
      simp [hi, Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  rw [← cnt, ← sum_add_distrib]
  apply sum_congr rfl; intro k _
  split <;> simp

theorem energy_measurable {n p : ℕ} (i : ℕ) (j : Fin p) :
    Measurable (columnEnergy (n:=n) i j) := by
  apply Finset.measurable_sum; intro k _
  by_cases h : k.val < i <;> simp only [h, if_true, if_false, not_false_eq_true] <;> fun_prop

def safeHybrid {p n : ℕ} (d : ℝ → ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (i : ℕ)
    (x : Rows n p) (z : Vec p) : Vec p :=
  fun j => ((∑ k : Fin n, if k.val < i then x k j else 0) +
    √((n-i:ℕ):ℝ) * (∑ k, A j k * z k)) /
    (√(n:ℝ) * d (columnEnergy i j x / (n:ℝ)))

def safeActual {p : ℕ} (d : ℝ → ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (n i : ℕ) : ℝ :=
  ∫ x : Rows n p, (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).real
    {z | safeHybrid d A i x z ∈ B} ∂(samples P n)

theorem hybrid_eq_safe {n p : ℕ} (hn : 0 < n) {d : ℝ → ℝ}
    (hd : ∀ t, 1/2 ≤ t → d t = √t) (A : Matrix (Fin p) (Fin p) ℝ) (i : ℕ)
    (x : Rows n p) (hx : x ∉ badColumns i) (z : Vec p) :
    hybrid A i x z = safeHybrid d A i x z := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  funext j
  have h : (n:ℝ)/2 ≤ columnEnergy i j x := le_of_not_gt fun e =>
    hx (Set.mem_iUnion₂.mpr ⟨j,mem_univ _,e⟩)
  have t : 1/2 ≤ columnEnergy i j x/(n:ℝ) := (le_div_iff₀ np).mpr (by linarith)
  unfold hybrid safeHybrid
  rw [hd _ t, ← sqrt_mul np.le, mul_div_cancel₀ _ np.ne', energy_eq]

private theorem kernel_measurable {n p : ℕ}
    (H : Rows n p → Vec p → Vec p) (mh : Measurable (Function.uncurry H))
    {B : Set (Vec p)} (rect : isRectangle B) :
    Measurable (fun x => (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).real
      {z | H x z ∈ B}) := by
  have mb : MeasurableSet B := by
    obtain ⟨I,h,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (h j).measurableSet
  exact (measurable_measure_prodMk_left (ν:=Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    (mh mb)).ennreal_toReal

theorem localization {p n : ℕ} (hn : 0 < n) {d : ℝ → ℝ}
    (md : Measurable d) (hd : ∀ t, 1/2 ≤ t → d t = √t)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (rect : isRectangle B) (i : ℕ) :
    |actual P A B n i - safeActual d P A B n i| ≤ (samples P n).real (badColumns i) := by
  let G := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let f := fun x : Rows n p => G.real {z | hybrid A i x z ∈ B}
  let g := fun x : Rows n p => G.real {z | safeHybrid d A i x z ∈ B}
  let num := fun (w : Rows n p × Vec p) (j : Fin p) =>
    (∑ k : Fin n, if k.val < i then w.1 k j else 0) +
      √((n-i:ℕ):ℝ) * (∑ k, A j k * w.2 k)
  have mn (j : Fin p) : Measurable (fun w => num w j) := by
    apply Measurable.add
    · apply Finset.measurable_sum; intro k _
      by_cases h : k.val < i <;> simp only [h, if_true, if_false, not_false_eq_true] <;> fun_prop
    · fun_prop
  have mf : Measurable f := by
    apply kernel_measurable _ _ rect
    apply measurable_pi_lambda; intro j
    simp only [Function.uncurry, hybrid, ← energy_eq]
    exact (mn j).div ((energy_measurable i j).comp measurable_fst).sqrt
  have mg : Measurable g := by
    apply kernel_measurable _ _ rect
    apply measurable_pi_lambda; intro j
    exact (mn j).div (measurable_const.mul (md.comp
      (((energy_measurable i j).comp measurable_fst).div_const _)))
  have mb : MeasurableSet (badColumns (p:=p) (n:=n) i) := by
    apply MeasurableSet.iUnion; intro j
    apply MeasurableSet.iUnion; intro _
    exact measurableSet_lt (energy_measurable i j) measurable_const
  letI : IsProbabilityMeasure G := Measure.pi.instIsProbabilityMeasure _
  have int {F : Rows n p → ℝ} (m : Measurable F)
      (h : ∀ x, 0 ≤ F x) (h' : ∀ x, F x ≤ 1) : Integrable F (samples P n) := by
    apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h x)]; exact h' x
  have f0 (x) : 0 ≤ f x := measureReal_nonneg
  have g0 (x) : 0 ≤ g x := measureReal_nonneg
  have f1 (x) : f x ≤ 1 := measureReal_le_one
  have g1 (x) : g x ≤ 1 := measureReal_le_one
  have fi := int mf f0 f1
  have gi := int mg g0 g1
  have bd (x : Rows n p) : |f x - g x| ≤ (badColumns i).indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ badColumns i
    · rw [Set.indicator_of_mem hx, abs_le]; constructor <;> linarith [f0 x,g0 x,f1 x,g1 x]
    · have eq : f x = g x := by simp only [f, g, hybrid_eq_safe hn hd A i x hx]
      rw [Set.indicator_of_not_mem hx, eq, sub_self, abs_zero]
  change |(∫ x, f x ∂(samples P n)) - ∫ x, g x ∂(samples P n)| ≤ _
  rw [← integral_sub fi gi]
  apply abs_integral_le_integral_abs.trans
  have b := integral_mono (fi.sub gi).abs ((integrable_const (1:ℝ)).indicator mb) bd
  rw [integral_indicator mb, setIntegral_const, smul_eq_mul, mul_one] at b
  exact b

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.localization
