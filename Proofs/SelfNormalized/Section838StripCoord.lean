import SelfNormalized.Section838StripBudget
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 550000

theorem cut_risk (law : dataClass P M κ U) (j : Fin p) (h : ℝ) :
    let v := fun x : Vec p => cut h (x j)
    Measurable v ∧ Integrable (fun x => v x^2) (P : Measure (Vec p)) ∧
       (∫ x, v x^2 ∂(P : Measure (Vec p))) ≤ 1 := by
  intro v
  have vm : Measurable v := (cut_measurable h).comp (measurable_pi_apply j)
  have e := (law.1 j).2.1
  have i : Integrable (fun x : Vec p => x j ^2) (P : Measure (Vec p)) := by
    by_contra h
    rw [integral_undef h] at e
    norm_num at e
  have le (x : Vec p) : v x ^2 ≤ x j ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le h (x j)) 2
  have vi : Integrable (fun x => v x^2) (P : Measure (Vec p)) :=
    i.mono' (vm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact le x)
  exact ⟨vm,vi,(integral_mono vi i le).trans_eq e⟩

theorem cut_cap [NeZero n] [NeZero p]
    (ss : |s| ≤ L₀*√(logSize n p)) (dd : logSize n p ≤ D) (rn : 0 ≤ r) (j : Fin p) :
    let h := r*√n/√(logSize n p)
    (s / √n)^2 ≤ L₀^2*(D/n) ∧
    ∀ x : Vec p, |(s/√n)*cut h (x j)| ≤ L₀*r := by
  intro h
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have sp := sqrt_pos.mpr np
  have ep := sqrt_pos.mpr dp
  constructor
  · have v := pow_le_pow_left₀ (abs_nonneg _) ss 2
    rw [sq_abs, mul_pow, sq_sqrt dp.le] at v
    rw [div_pow,sq_sqrt np.le,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (v.trans (mul_le_mul_of_nonneg_left dd (sq_nonneg _))) np.le
  · intro x
    rw [abs_mul,abs_div,abs_of_pos sp]
    have hp : 0 ≤ h := by unfold h; positivity
    refine (mul_le_mul (div_le_div_of_nonneg_right ss sp.le) (abs_cut_cap hp (x j))
      (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans ss) sp.le)).trans_eq ?_
    unfold h
    field_simp; ring

#print axioms cut_risk
#print axioms cut_cap
variable (w : Weights ι p)
variable [NeZero m] [NeZero n] [NeZero p]

def tilt (n m : ℕ) (P : ProbabilityMeasure (Vec p)) (s r : ℝ) (j : Fin p) :=
  (Base.sample P m).tilted
    (fun x=>∑ i,(s/√n)*cut (r*√n/√(logSize n p)) (x i j))

theorem prices
    (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (size : m ≤ n) (bal : n ≤ 3*m) (dd : logSize n p ≤ D) (dsmall : d^2 ≤ D/n)
    (rs : logSize n p^3/n ≤ 1) (hn : 0 ≤ H) (cn : 0 ≤ c)
    (nn : ∀ j,0 ≤ ω j) (ws : ∑ j, ω j ≤ C)
    (rn : 0 ≤ r) (ss : |s| ≤ L₀*√(logSize n p)) :
    let W := half (m:=m) w n D M τ B L d (rowScore P w τ d) H c ω
    let b := budget n p M τ (L₀*r) B (L₀^2) L D C H c
    (Integrable W (Base.sample P m) ∧ (∫ x,W x ∂Base.sample P m) ≤ b) ∧
    ∀ j, Integrable W (tilt n m P s r j) ∧ (∫ x,W x ∂tilt n m P s r j) ≤ b := by
  intro W b
  have h (z : ℝ) (sz : |z| ≤ L₀*√(logSize n p)) (j : Fin p) :
      Integrable W (tilt n m P z r j) ∧ (∫ x,W x ∂tilt n m P z r j) ≤ b := by
    obtain ⟨vm,v2,vb⟩ := cut_risk law j (r*√n/√(logSize n p))
    obtain ⟨a2,cap⟩ := cut_cap sz dd rn j
    have r0 := tilted_budget (τ:=τ) (v:=fun x : Vec p => cut (r*√n/√(logSize n p)) (x j)) (a:=z/√n) (A:=L₀*r) (K:=L₀^2) w law mn (sq_nonneg L₀) bn ln vm v2 vb cap size bal
      ((logSize_ge_one n p).trans dd) a2 dsmall rs hn cn nn ws
    exact r0
  refine ⟨?_,h s ss⟩
  have h0 := h 0 (by rw [abs_zero]; exact (abs_nonneg _).trans ss) 0
  have eq : tilt n m P 0 r 0 = Base.sample P m := by
    unfold tilt
    simp only [zero_div, zero_mul, sum_const_zero]
    exact tilted_const (Base.sample P m) 0
  rwa [eq] at h0

#print axioms prices
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
