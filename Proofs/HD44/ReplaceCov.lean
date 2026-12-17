import HD44.SwapDecay
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Perturb
open Mill Window
open Wild45 (setAt setAt_meas)
variable {E : Type*} [MeasurableSpace E]
    {Q : Fin n → ProbabilityMeasure E} {f : Fin n → E → ℂ} {g : (Fin n → E) → ℂ}
    {S : Finset (Fin n)}

def expect (Q : Fin n → ProbabilityMeasure E) (f : Fin n → E → ℂ) (i : Fin n) :=
  ∫ z,f i z ∂(Q i:Measure E)

theorem replace (Q : Fin n → ProbabilityMeasure E)
    (fm : ∀ i,Measurable (f i)) (fu : ∀ i y,‖f i y‖ ≤ 1)
    (gm : Measurable g) (gu : ∀ x,‖g x‖ ≤ 1)
    (i : Fin n) (z : E) (S : Finset (Fin n)) (hi : i ∉ S)
    {w : (Fin n → E) → ℝ} (wi : Integrable w (indRows Q))
    (bound : ∀ x, ‖f i (x i) - expect Q f i‖ * ‖g x - g (setAt i x z)‖ ≤ w x) :
    ‖∫ x,(∏ l ∈ insert i S,f l (x l))*g x ∂indRows Q‖ ≤
      ‖expect Q f i‖ * ‖∫ x,(∏ l ∈ S,f l (x l))*g x ∂indRows Q‖ +
      ∫ x,w x ∂indRows Q := by
  let A (x : Fin n → E) := ∏ l ∈ S,f l (x l)
  let B (x : Fin n → E) := A x*g x
  let B₀ (x : Fin n → E) := A x*g (setAt i x z)
  have m : Measurable A := Finset.measurable_prod _ fun l _ => (fm l).comp (measurable_pi_apply _)
  have h : Measurable B := m.mul gm
  have a : Measurable B₀ := m.mul (gm.comp ((setAt_meas i).comp
    (measurable_id.prodMk (measurable_const (a:=z)))))
  have bm (x) : ‖B x‖ ≤ 1 := by
    unfold B;rw [norm_mul];exact mul_le_one₀ (prod_unit S fu x) (norm_nonneg _) (gu x)
  have am (x) : ‖B₀ x‖ ≤ 1 := by
    unfold B₀;rw [norm_mul];exact mul_le_one₀ (prod_unit S fu x) (norm_nonneg _) (gu _)
  have intB := complex_bdd (μ:=indRows Q) h bm
  have int0 := complex_bdd (μ:=indRows Q) a am
  have m₁ : Measurable (fun x : Fin n → E => f i (x i)) := (fm i).comp (measurable_pi_apply i)
  have v₁ := complex_bdd (μ:=indRows Q) (m₁.mul h) (C:=1)
    (fun x => (norm_mul _ _).le.trans (mul_le_one₀ (fu i _) (norm_nonneg _) (bm x)))
  have v₂ := complex_bdd (μ:=indRows Q) (m₁.mul a) (C:=1)
    (fun x => (norm_mul _ _).le.trans (mul_le_one₀ (fu i _) (norm_nonneg _) (am x)))
  have fixed (x : Fin n → E) (y : E) : B₀ (setAt i x y) = B₀ x := by
    have l : A (setAt i x y) = A x := by
      apply prod_congr rfl
      intro k hk;have ne : k ≠ i := by rintro rfl;exact hi hk
      simp [setAt,ne]
    have v : setAt i (setAt i x y) z = setAt i x z := by
      funext k;by_cases u : k=i <;> simp [setAt,u]
    unfold B₀; rw [l,v]
  have v := refresh_factor Q i (f i) B₀ (m₁.mul a) v₂ fixed
  have id (x : Fin n → E) :
      (∏ l ∈ insert i S,f l (x l))*g x = f i (x i)*B x := by
    rw [prod_insert hi,mul_assoc]
  simp_rw [id]
  let D := expect Q f i
  have e : (∫ x,f i (x i)*B x ∂indRows Q) - D*(∫ x,B x ∂indRows Q) =
      ∫ x, ((f i (x i)*B x - D*B x) - (f i (x i)*B₀ x - D*B₀ x)) ∂indRows Q := by
    have s := integral_sub (v₁.sub (intB.const_mul D)) (v₂.sub (int0.const_mul D))
    simp only [Pi.sub_apply] at s
    rw [s,
      integral_sub v₁ (intB.const_mul D),integral_sub v₂ (int0.const_mul D),
      integral_const_mul,integral_const_mul,v]
    unfold D expect;ring
  have r := norm_sub_le (D*(∫ x,B x ∂indRows Q))
    (D*(∫ x,B x ∂indRows Q)-(∫ x,f i (x i)*B x ∂indRows Q))
  rw [sub_sub_cancel,norm_sub_rev,e,norm_mul,add_comm] at r
  rw [add_comm]
  apply r.trans
  refine add_le_add (norm_integral_le_of_norm_le wi (ae_of_all _ ?_)) le_rfl
  intro x
  rw [show f i (x i)*B x - D*B x - (f i (x i)*B₀ x - D*B₀ x) =
    A x*((f i (x i)-D)*(g x-g (setAt i x z))) by unfold B B₀;ring,
    norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (prod_unit S fu x)).trans (bound x)
end Perturb
end HD44.Six
