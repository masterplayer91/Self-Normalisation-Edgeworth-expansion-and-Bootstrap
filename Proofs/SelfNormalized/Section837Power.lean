import SelfNormalized.Section837Norm
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
variable {i j m : ℕ}

def Mag (R : ℝ) (i : ℕ) (x : ℝ) := |x| ≤ R^i

theorem Mag.first (h : |a| ≤ R) : Mag R 1 a := by simpa [Mag] using h
theorem Mag.unit (h : |a| ≤ 1) : Mag R 0 a := by simpa [Mag] using h

theorem Mag.raise (h : Mag R i a) (r : 1 ≤ R) (ij : i ≤ j) : Mag R j a :=
  le_trans h (pow_le_pow_right₀ r ij)

theorem Mag.times (h : Mag R i a) (g : Mag R j b) : Mag R (i+j) (a*b) := by
  rw [Mag,abs_mul,pow_add]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Mag.half (h : Mag R i a) : Mag R i (a/2) := by
  rw [Mag,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_trans (by linarith [abs_nonneg a] : |a|/2 ≤ |a|) h

theorem Mag.neg (h : Mag R i a) : Mag R i (-a) := by rwa [Mag,abs_neg]
theorem Mag.squared (h : Mag R i a) : Mag R (i+i) (a^2) := by rw [sq]; exact h.times h

theorem Mag.plus (h : Mag R i a) (g : Mag R i b) (r : 2 ≤ R) : Mag R (i+1) (a+b) := by
  have nn := (abs_nonneg _).trans h
  rw [Mag,pow_succ]
  exact (abs_add_le ..).trans ((add_le_add h g).trans
    ((mul_two (R^i)).ge.trans (mul_le_mul_of_nonneg_left r nn)))

theorem mag_sum {f : Fin m → ℝ} (h : ∀ i', Mag R i (f i')) (size : (m:ℝ) ≤ R) :
    Mag R (1+i) (∑ i',f i') := by
  have r := (Nat.cast_nonneg (α:=ℝ) m).trans size
  rw [Mag,pow_add,pow_one]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem Sq.raise (h : Sq μ f (R^i)) (r : 1 ≤ R) (ij : i ≤ j) :
    Sq μ f (R^j) := h.mono (pow_le_pow_right₀ r ij)
theorem Sq.scale (h : Sq μ f (R^i)) (c : Mag R j a) :
    Sq μ (fun z => a*f z) (R^(j+i)) := by rw [pow_add]; exact h.smul c

theorem Sq.plus (h : Sq μ f (R^i)) (g₁ : Sq μ g (R^i)) (r : 2 ≤ R) :
    Sq μ (fun z => f z + g z) (R^(i+2)) := by
  rw [pow_add]
  refine (h.add g₁).mono ?_
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) r 2) h.pos
  linarith only [q]

theorem sq_sum {F : Fin m → Ω → ℝ} (size : (m:ℝ) ≤ R)
    (h : ∀ j',Sq μ (F j') (R^i)) :
    Sq μ (fun z => ∑ j', F j' z) (R^(1+i)) := by
  have r := (Nat.cast_nonneg (α:=ℝ) m).trans size
  rw [pow_add,pow_one]
  exact Sq.sum h (by positivity) size
#print axioms sq_sum
end OrdinaryWildThreeHalves.Calibration.Endpoints
