import HD44.Six
import Wild45.Refresh
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45 (setAt setAt_meas)
variable {E : Type*} [MeasurableSpace E] (Q : Fin n → ProbabilityMeasure E)

abbrev indRows (Q : Fin n → ProbabilityMeasure E) := Measure.pi fun i => (Q i : Measure E)

theorem refresh_mp (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → E) × E => setAt i p.1 p.2)
      ((indRows Q).prod (Q i:Measure E)) (indRows Q) := by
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
    indRows,Measure.pi_pi, ← Finset.prod_erase_mul _ _ (mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => (Q j : Measure E) (s j)) (mem_univ i)]
  have r : (∏ j ∈ univ.erase i, (Q j : Measure E) (u j)) = ∏ j ∈ univ.erase i, (Q j : Measure E) (s j) :=
    prod_congr rfl (fun j hj => by simp [u,(mem_erase.mp hj).1])
  rw [r]
  simp [u]


def Uses (S : Finset (Fin n)) (g : (Fin n → E) → ℂ) :=
  ∀ i, i ∉ S → ∀ x y, g (setAt i x y) = g x

theorem refresh_factor (i : Fin n) (f : E → ℂ) (g : (Fin n → E) → ℂ)
    (m : Measurable (fun x => f (x i)*g x))
    (hi : Integrable (fun x => f (x i)*g x) (indRows Q))
    (ig : ∀ x y, g (setAt i x y) = g x) :
    (∫ x, f (x i)*g x ∂indRows Q) = (∫ y,f y ∂(Q i : Measure E)) * ∫ x,g x ∂indRows Q := by
  have p := refresh_mp Q i
  have z := (p.integrable_comp m.aestronglyMeasurable).mpr hi
  have r := integral_map (μ:=(indRows Q).prod (Q i:Measure E)) p.measurable.aemeasurable
    m.aestronglyMeasurable
  rw [p.map_eq] at r
  simp only [Function.comp_def] at z
  rw [r,integral_prod _ z,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,ig,show ∀ y, setAt i x y i = y by simp [setAt],
    integral_mul_const]

theorem complex_bdd {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℂ} (m : Measurable f) (cap : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' m.aestronglyMeasurable (ae_of_all _ cap)

theorem prod_unit (S : Finset (Fin n)) {f : Fin n → E → ℂ} (fu : ∀ i y, ‖f i y‖ ≤ 1)
    (x : Fin n → E) : ‖∏ i ∈ S, f i (x i)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => fu i _)


variable {f : Fin n → E → ℂ} {g : (Fin n → E) → ℂ}
    {loss : Fin n → ℝ} {T : Finset (Fin n)}

theorem decouple (fm : ∀ i, Measurable (f i)) (fu : ∀ i y, ‖f i y‖ ≤ 1)
    (du : ∀ i, loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,f i y ∂(Q i:Measure E)‖ ≤ exp (-(loss i)))
    (bp : 0 ≤ C) (gm : Measurable g) (gb : ∀ x, ‖g x‖ ≤ C) (gs : Uses T g)
    (A : Finset (Fin n)) :
    ‖∫ x, (∏ i ∈ A, f i (x i))*g x ∂indRows Q‖ ≤
        C * exp ((∑ i ∈ A, if i ∈ T then (1:ℝ) else 0) - ∑ i ∈ A, loss i) := by
  induction A using Finset.induction_on generalizing g with
  | empty =>
    simp only [prod_empty,one_mul,sum_empty,sub_zero,exp_zero,mul_one]
    simpa using norm_integral_le_of_norm_le_const (μ:=indRows Q) (ae_of_all _ gb)
  | @insert i A ia ih =>
    rw [sum_insert ia,sum_insert ia]
    have pr (x : Fin n → E) := prod_unit A fu x
    have m : Measurable (fun x : Fin n → E => ∏ j ∈ A,f j (x j)) := by
      exact Finset.measurable_prod _ fun j _ => (fm j).comp (measurable_pi_apply _)
    by_cases it : i ∈ T
    · let h := fun x => f i (x i)*g x
      have hs : Uses T h := by
        intro j hj x y
        have ne : i ≠ j := fun e => hj (e ▸ it)
        simp only [h,gs j hj x y,show setAt j x y i = x i by simp [setAt,ne]]
      have hb (x) : ‖h x‖ ≤ C := by
        rw [show h x = _ from rfl,norm_mul]
        exact (mul_le_mul (fu i _) (gb x) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
      simp only [prod_insert ia,if_pos it]
      have eq (x : Fin n → E) :
          f i (x i)*(∏ j ∈ A,f j (x j))*g x = (∏ j ∈ A,f j (x j))*h x := by unfold h;ring
      simp_rw [eq]
      refine (ih (((fm i).comp (measurable_pi_apply i)).mul gm) hb hs).trans ?_
      apply mul_le_mul_of_nonneg_left _ bp
      apply exp_le_exp.mpr
      linarith [du i]
    · let h := fun x => (∏ j ∈ A, f j (x j))*g x
      have he (x y) : h (setAt i x y) = h x := by
        unfold h;rw [gs i it]
        congr 1
        apply prod_congr rfl
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [setAt,ne]
      have m' : Measurable (fun x => f i (x i)*h x) :=
        ((fm i).comp (measurable_pi_apply i)).mul (m.mul gm)
      have b' (x) : ‖f i (x i)*h x‖ ≤ C := by
        unfold h;rw [norm_mul,norm_mul]
        exact (mul_le_mul (fu i _) (mul_le_mul (pr _) (gb _) (norm_nonneg _) zero_le_one)
          (by positivity) zero_le_one).trans_eq (by ring)
      simp only [prod_insert ia,mul_assoc,if_neg it,zero_add]
      rw [refresh_factor Q i (f i) h m' (complex_bdd m' b') he,norm_mul]
      refine (mul_le_mul (dec i) (ih gm gb gs) (norm_nonneg _) (exp_nonneg _)).trans_eq ?_
      rw [mul_left_comm,←exp_add]; congr 2; ring

end HD44.Six
