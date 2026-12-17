import CurveIntegral
/-! Parameter set for the fixed-p Gaussian estimate, without new assumptions
on the probability model. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open GaussianOrthant (bil covariance_precision_bounds)
open scoped BigOperators Topology Matrix

structure Datum (p : ℕ) (κ K : ℝ) where
  A : Matrix (Fin p) (Fin p) ℝ
  H : Matrix (Fin p) (Fin p) ℝ
  B : Set (Vec p)
  x : Vec p
  inv : H * (A * A.transpose) = 1
  event : MeasurableSet B
  entries : ∀ i j, |H i j| ≤ κ⁻¹
  lower : ∀ y, K⁻¹ * qsize y ≤ bil H y y
  upper : ∀ y, bil H y y ≤ κ⁻¹ * qsize y

variable {p : ℕ} {κ K : ℝ}

theorem precision_entry (R H : Matrix (Fin p) (Fin p) ℝ) (iv : H*R = 1)
    (kp : 0 < κ) (lo : ∀ y : Vec p, κ * qsize y ≤ bil R y y) (i j : Fin p) :
    |H i j| ≤ κ⁻¹ := by
  have e : bil R (H i) (H i) = H i i := by
    unfold bil
    rw [Finset.sum_comm]
    have step (k : Fin p) : (∑ l, H i l * (R l k * H i k)) =
        (1 : Matrix (Fin p) (Fin p) ℝ) i k * H i k := by
      rw [←iv,Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [step,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ, if_true]
  have each (k : Fin p) : κ * (H i k)^2 ≤ H i i := by
    have b : (H i k)^2 ≤ qsize (H i) :=
      Finset.single_le_sum (fun l _ => sq_nonneg (H i l)) (Finset.mem_univ k)
    exact ((mul_le_mul_of_nonneg_left b kp.le).trans (lo (H i))).trans_eq e
  have diag : H i i ≤ κ⁻¹ := by
    by_cases hp : 0 < H i i
    · rw [←one_div, le_div_iff₀ kp]
      exact le_of_mul_le_mul_right (by nlinarith only [each i]) hp
    exact (le_of_not_gt hp).trans (inv_pos.mpr kp).le
  apply abs_le_of_sq_le_sq _ (inv_pos.mpr kp).le
  apply le_of_mul_le_mul_left _ kp
  exact (each j).trans (diag.trans_eq (by field_simp; ring))

def modelDatum (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (kp : 0 < κ) (Kp : 0 < K) (sp : spectralBounds P κ K)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j) {B : Set (Vec p)} (mb : MeasurableSet B)
    (x : Vec p) : Datum p κ K := by
  let R := A * A.transpose
  have e : R = correl P := by ext i j; exact fac i j
  have sy (i j : Fin p) : R i j = R j i := by rw [e]; simp [correl,mul_comm]
  have lo (z : Vec p) : κ * (∑ i,z i^2) ≤ bil R z z := by
    simpa [bil,e,mul_assoc] using (sp z).1
  have hi (z : Vec p) : bil R z z ≤ K * (∑ i,z i^2) := by
    simpa [bil,e,mul_assoc] using (sp z).2
  have b := covariance_precision_bounds R sy kp Kp lo hi
  exact ⟨A,R⁻¹,B,x,b.1,mb,precision_entry R _ b.1 kp lo,b.2.2.1,b.2.2.2⟩

def Z (d : Datum p κ K) : ℝ := ∫ y, shape d.H y

theorem normalizer_uniform (p : ℕ) (kp : 0 < κ) (Kp : 0 < K) :
    ∃ C : ℝ, ∀ d : Datum p κ K, |(Z d)⁻¹| ≤ C := by
  let low := fun y : Vec p => exp (-(κ⁻¹/2)*qsize y)
  have li : Integrable low := radial_integrable _ (by positivity)
  have lp : 0 < ∫ y, low y := by
    apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:Vec p)) _ li
      (fun y => (exp_pos _).le) (exp_pos _).ne'
    unfold low qsize; fun_prop
  refine ⟨(∫ y,low y)⁻¹, ?_⟩
  intro d
  have hi : Integrable (shape d.H) := by
    apply (radial_integrable (p:=p) (K⁻¹/2) (by positivity)).mono'
      (show Measurable (shape d.H) by unfold shape bil; fun_prop).aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,shape,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by linarith [d.lower y])
  have lb : (∫ y,low y) ≤ Z d := by
    apply integral_mono li hi
    intro y
    unfold low shape
    exact exp_le_exp.mpr (by linarith [d.upper y])
  rw [abs_inv,abs_of_pos (lp.trans_le lb)]
  exact inv_anti₀ lp lb

def window (x : Vec p) := {t : ℝ | |t| < 3/4 ∧ |t| * size x < 2}

theorem window_open (x : Vec p) : IsOpen (window x) :=
  (isOpen_lt continuous_abs continuous_const).inter
    (isOpen_lt (continuous_abs.mul continuous_const) continuous_const)

theorem window_zero (x : Vec p) : 0 ∈ window x := by
  simp [window]

theorem window_small {n : ℕ} (hn : 4 ≤ n) {x : Vec p} (hx : ‖x‖ ≤ √(n:ℝ)) :
    Icc 0 (stepSize n) ⊆ window x := by
  have sq : 2 ≤ √(n:ℝ) := by
    have h : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact (le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by linarith)
  have sp : 0 < √(n:ℝ) := by linarith
  intro t ht
  have ht' : |t| ≤ (√(n:ℝ))⁻¹ := by rw [abs_of_nonneg ht.1]; exact ht.2
  refine ⟨?_,?_⟩
  · exact ht'.trans_lt ((inv_anti₀ (by norm_num) sq).trans_lt (by norm_num))
  · have sz : size x ≤ √(n:ℝ) := max_le (by linarith) hx
    exact (mul_le_mul ht' sz (size_pos x).le (inv_pos.mpr sp).le).trans_lt
      (by rw [inv_mul_cancel₀ sp.ne']; norm_num)

end SelfNormalized.FixedEndpoint.Curve
#print axioms SelfNormalized.FixedEndpoint.Curve.normalizer_uniform
