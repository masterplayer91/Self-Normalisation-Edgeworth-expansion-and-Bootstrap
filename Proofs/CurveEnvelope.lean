import CurveControl

/-! Uniform domination, with no dependence on the rectangle or row law. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology
variable {ι : Type*} {p : ℕ} {U : ι → Set ℝ} {w : ι → ℝ} {f g : Kernel ι p}

theorem qnonneg (y : Vec p) : 0 ≤ qsize y :=
  Finset.sum_nonneg fun i _ => sq_nonneg (y i)

theorem Controlled.envelope (hf : Controlled U w f) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ U i, ∀ y, |f i t y| ≤ C * exp (a * qsize y) := by
  have unit (b : ℝ) (hb : 0 ≤ b) (y : Vec p) : b ≤ b * exp (a*qsize y) :=
    le_mul_of_one_le_right hb (one_le_exp (mul_nonneg ha.le (qnonneg y)))
  induction hf generalizing a with
  | constant f b =>
    obtain ⟨C,h⟩ := b
    exact ⟨|C|,abs_nonneg _,fun i _ _ y => (h i).trans ((le_abs_self C).trans (unit _ (abs_nonneg _) y))⟩
  | linear a _ b =>
    obtain ⟨C,h⟩ := b
    exact ⟨|C|,abs_nonneg _,fun i t ht y => (h i t ht).trans
      ((le_abs_self C).trans (unit _ (abs_nonneg _) y))⟩
  | spatial j =>
    refine ⟨1+(4*a)⁻¹,by positivity,?_⟩
    intro _ _ _ y
    have sq : (y j)^2 ≤ qsize y :=
      Finset.single_le_sum (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
    have ab : |y j| ≤ a*(y j)^2+(4*a)⁻¹ := by
      have z := sq_nonneg (2*a*|y j|-1)
      have h4 : 0 < 4*a := by positivity
      rw [← sub_le_iff_le_add', inv_eq_one_div, le_div_iff₀ h4, ←sq_abs (y j)]
      nlinarith
    have c := unit (4*a)⁻¹ (by positivity) y
    linarith [add_one_le_exp (a*qsize y),mul_le_mul_of_nonneg_left sq ha.le]
  | add _ _ ih jh =>
    obtain ⟨C,hC,bc⟩ := ih a ha unit
    obtain ⟨D,hD,bd⟩ := jh a ha unit
    refine ⟨C+D, by positivity, ?_⟩
    intro i t ht y
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (bc i t ht y) (bd i t ht y))
  | mul _ _ ih jh =>
    have ah : 0 < a/2 := by positivity
    have uh (b : ℝ) (hb : 0 ≤ b) (y : Vec p) : b ≤ b * exp (a/2*qsize y) :=
      le_mul_of_one_le_right hb (one_le_exp (mul_nonneg ah.le (qnonneg y)))
    obtain ⟨C,hC,bc⟩ := ih (a/2) ah uh
    obtain ⟨D,hD,bd⟩ := jh (a/2) ah uh
    refine ⟨C*D,by positivity,?_⟩
    intro i t ht y
    rw [abs_mul]
    apply (mul_le_mul (bc i t ht y) (bd i t ht y) (abs_nonneg _) (by positivity)).trans_eq
    rw [mul_mul_mul_comm,←exp_add,show a/2*qsize y+a/2*qsize y=a*qsize y by ring]
  | inv _ pos _ =>
    obtain ⟨δ,hδ,b⟩ := pos
    refine ⟨δ⁻¹,by positivity,?_⟩
    intro i t ht y
    rw [abs_inv,abs_of_pos (hδ.trans_le (b i t ht y))]
    exact (inv_anti₀ hδ (b i t ht y)).trans (unit _ (inv_pos.mpr hδ).le y)
  | @sqrt f _ pos ih =>
    obtain ⟨C,hC,bc⟩ := ih a ha unit
    refine ⟨C+1,by positivity,?_⟩
    intro i t ht y
    have e : √(f i t y) ≤ |f i t y| + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [le_abs_self (f i t y),abs_nonneg (f i t y)]⟩
    rw [abs_of_nonneg (sqrt_nonneg _), add_mul]
    exact e.trans (add_le_add (bc i t ht y) (unit 1 zero_le_one y))

def testIntegral (B : ι → Set (Vec p)) (f g : Kernel ι p) (i : ι) (t : ℝ) :=
  ∫ y in B i, f i t y * exp (g i t y)

def Decays (U : ι → Set ℝ) (g : Kernel ι p) :=
  ∃ c L : ℝ, 0 < c ∧ ∀ i, ∀ t ∈ U i, ∀ y, g i t y ≤ L - c*qsize y

theorem integrable_envelope (hf : Controlled U w f) (dg : Decays U g) :
    ∃ b : Vec p → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ i, ∀ t ∈ U i, ∀ y, ‖f i t y * exp (g i t y)‖ ≤ b y := by
  obtain ⟨c,L,cp,d⟩ := dg
  obtain ⟨C,c0,H⟩ := hf.envelope (c/2) (by positivity)
  refine ⟨fun y => (C*exp L)*exp (-(c/2)*qsize y),
    (radial_integrable (c/2) (by positivity)).const_mul _,fun _ => by positivity,?_⟩
  intro i t ht y
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul (H i t ht y) (exp_le_exp.mpr (d i t ht y)) (exp_pos _).le (by positivity)).trans_eq
  dsimp only
  rw [mul_assoc,←exp_add,mul_assoc,←exp_add]
  congr 2; ring

theorem uniform_integral (B : ι → Set (Vec p)) (hf : Controlled U w f)
    (hg : Controlled U w g) (dg : Decays U g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ U i, |testIntegral B f g i t| ≤ C := by
  obtain ⟨b,bi,b0,bd⟩ := integrable_envelope hf dg
  refine ⟨∫ y,b y, integral_nonneg b0,?_⟩
  intro i t ht
  have fi := bi.mono' (((hf.measurable i t).mul (hg.measurable i t).exp).aestronglyMeasurable)
    (ae_of_all _ (bd i t ht))
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono fi.restrict.abs bi.restrict (bd i t ht)).trans
    (setIntegral_le_integral bi (ae_of_all _ b0))

end SelfNormalized.FixedEndpoint.Curve
