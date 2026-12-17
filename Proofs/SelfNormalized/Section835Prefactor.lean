import SelfNormalized.Section835Cubic
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

/-- Gaussian comparison at the lower threshold covering both endpoints.
The positive part lets the same inequality handle bounded p. -/
structure CentralBound (p : ℕ) (t D L A : ℝ) : Prop where
  dim : 0 < D
  coeff : 0 ≤ L
  scale : 0 ≤ A
  height : (1 + max t 0)^2 ≤ A*D
  mass : (p:ℝ)*exp (-(max t 0)^2/2) ≤ L*(1+max t 0)

def tailConst (C L E : ℝ) := 2*(1+C)*L*exp E

variable {L E q U : ℝ}

theorem tailConst_basic (cn : 0 ≤ C) (ln : 0 ≤ L) (en : 0 ≤ E) :
    2*L ≤ tailConst C L E ∧ 2*C*L*exp E ≤ tailConst C L E := by
  have hh : 2*L ≤ 2*(1+C)*L := by nlinarith only [mul_nonneg cn ln]
  exact ⟨hh.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr en)),
    mul_le_mul_of_nonneg_right (by nlinarith only [ln]) (exp_nonneg E)⟩

theorem large_price [NeZero p] (b : CentralBound p t D L A)
    (cn : 0 ≤ C) (en : 1 ≤ E) :
    1 ≤ tailConst C L E*(1/(p:ℝ))*exp ((E+1)*((max t 0)^2/2)) := by
  let v := max t 0
  have vp : 0 ≤ v := le_max_right ..
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have aux : 1+v ≤ 2*exp (v^2/2) := by
    linarith only [sq_nonneg (v-1),sq_nonneg v,add_one_le_exp (v^2/2)]
  have h : (p:ℝ) ≤ tailConst C L E*exp ((E+1)*(v^2/2)) := by
    calc
      _ = (p*exp (-v^2/2))*exp (v^2/2) := by rw [mul_assoc,←exp_add];ring_nf; simp
      _ ≤ L*(1+v)*exp (v^2/2) := mul_le_mul_of_nonneg_right b.mass (exp_nonneg _)
      _ ≤ L*(2*exp (v^2/2))*exp (v^2/2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux b.coeff) (exp_nonneg _)
      _ = (2*L)*exp (v^2) := by rw [show L*(2*exp (v^2/2))*exp (v^2/2) = (2*L)*(exp (v^2/2)*exp (v^2/2)) by ring,←exp_add,add_halves]
      _ ≤ _ := mul_le_mul (tailConst_basic cn b.coeff (zero_le_one.trans en)).1
        (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right en (sq_nonneg v)]))
        (exp_nonneg _) (le_trans (mul_nonneg (by norm_num) b.coeff)
          (tailConst_basic cn b.coeff (zero_le_one.trans en)).1)
  rw [show tailConst C L E*(1/(p:ℝ))*exp ((E+1)*((max t 0)^2/2)) =
      tailConst C L E*exp ((E+1)*(v^2/2))/p by unfold v;ring,le_div_iff₀ pp,one_mul]
  exact h

theorem prefactor [NeZero p] (b : CentralBound p t D L A)
    (un : 0 ≤ U) (tn : 0 ≤ t) (qn : 0 ≤ q) (tq : t ≤ 2*q)
    (cn : 0 ≤ C) (en : 0 ≤ E) :
    C*exp (-(q^2)/2)/(1+q)*exp (E*(1+U)) ≤
      tailConst C L E*((1:ℝ)/p)*exp ((t^2-q^2)/2+(E+1-1/2)*U) := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ht := b.mass
  rw [max_eq_left tn] at ht
  have u : (p:ℝ)*exp (-(t^2)/2) ≤ 2*L*(1+q) :=
    ht.trans (by nlinarith only [mul_le_mul_of_nonneg_left tq b.coeff,b.coeff])
  have g : C*exp (-(t^2)/2)/(1+q)*exp E ≤ tailConst C L E*((1:ℝ)/p) := by
    rw [←mul_div_assoc (tailConst C L E) 1,div_mul_eq_mul_div,mul_one,div_le_div_iff₀ (by positivity) pp]
    have h := mul_le_mul_of_nonneg_left u (show 0 ≤ C*exp E by positivity)
    have h' := mul_le_mul_of_nonneg_right (tailConst_basic cn b.coeff en).2 (show 0 ≤ 1+q by positivity)
    linarith only [h,h']
  let z := (t^2-q^2)/2+E*U
  calc
    _ = C*exp (-(t^2)/2)/(1+q)*exp E*exp z := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
        mul_assoc,←exp_add,mul_assoc,←exp_add,mul_assoc,←exp_add]
      unfold z; ring_nf
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right g (exp_nonneg z)
      refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ?_)
      · unfold z;linarith
      · unfold tailConst;have := b.coeff;positivity

end OrdinaryWildThreeHalves.Calibration.Endpoints
