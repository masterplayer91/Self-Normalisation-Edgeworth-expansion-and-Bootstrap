import SelfNormalized.Section833Budget
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {A B L τ r g s W h ρ : ℝ}

/-- All widths used in the comparison are observable block functions.
The deterministic price of the approximation can be paid in either block. -/
theorem pad_control (n : ℕ) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (rn : 0 ≤ r) (rd : r ≤ D) (gn : 0 ≤ g) (gb : g ≤ B*√D)
    (sl : 1+|s| ≤ L*√D) (wn : 0 ≤ W) (pn : 0 ≤ ρ) (pu : ρ ≤ 1) (τ h : ℝ) :
    let w := pad n D M τ B L W (h^2)/√D
    g*(charge (6*M) M τ*(r/n)+W) ≤ w ∧
    (1+|s|)*(g*ρ*h)^2 ≤ w ∧ L*(D^2/n) ≤ w ∧ 0 ≤ w := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one dn
  have sp := sqrt_pos.mpr dp
  have c := charge_pos mn τ
  have t : √D ≤ D := (sqrt_le_iff).mpr ⟨dp.le,by nlinarith⟩
  intro w
  let f := B*D*(charge (6*M) M τ*(D/n)+W)
  let y := L*B^2*D^2*(h^2)
  let z := L*(D^3/(n:ℝ))
  have fn : 0 ≤ f := by unfold f; positivity
  have yn : 0 ≤ y := by unfold y; positivity
  have zn : 0 ≤ z := by unfold z; positivity
  change _ ≤ (f+y+z)/√D ∧ _ ≤ (f+y+z)/√D ∧ _ ≤ (f+y+z)/√D ∧ 0 ≤ (f+y+z)/√D
  refine ⟨(le_div_iff₀ sp).mpr ?_,(le_div_iff₀ sp).mpr ?_,(le_div_iff₀ sp).mpr ?_,by positivity⟩
  · refine le_trans ?_ (show f ≤ f+y+z by linarith)
    have b := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right rd (Nat.cast_nonneg n)) c
    refine (mul_le_mul_of_nonneg_right (mul_le_mul gb (add_le_add b (le_refl W))
      (by positivity) (by positivity)) sp.le).trans_eq ?_
    unfold f
    rw [show B*√D*(charge (6*M) M τ*(D/n)+W)*√D =
        B*(√D)^2*(charge (6*M) M τ*(D/n)+W) by ring,sq_sqrt dp.le]
  · refine le_trans ?_ (show y ≤ f+y+z by linarith)
    have gm : g*ρ ≤ B*√D := (mul_le_of_le_one_right gn pu).trans gb
    rw [mul_pow (g*ρ) h]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) gm 2) (sq_nonneg h)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul sl a (by positivity) (by positivity)) sp.le).trans_eq ?_
    unfold y
    rw [mul_pow B, sq_sqrt dp.le]
    have b := congrArg (fun x : ℝ => L * B^2 * D * h^2 * x) (sq_sqrt dp.le)
    dsimp at b
    linarith only [b]
  · refine le_trans ?_ (show z ≤ f+y+z by linarith)
    exact (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ L*(D^2/(n:ℝ)))).trans_eq (by unfold z; ring)

#print axioms pad_control

end OrdinaryWildThreeHalves.Calibration
