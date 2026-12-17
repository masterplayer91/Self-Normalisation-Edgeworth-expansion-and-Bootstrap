/-
  (W3), step 2: the weighted sums of the resampled array. With `z = dev x`,
  `m_j(w) = Σₖ wₖ z_kj / n` and `Q_jl(w) = Σᵢ dev(resample x w)_ij dev(resample x w)_il`:
  * `Q_resample`: `Q_jl(w) = Σᵢ wᵢ² z_ij z_il - n m_j m_l`;
  * `corr_resample_eq`: the lifted correlation `Σᵢ liftA_ji liftA_li` of the resampled array equals
    `(ρ_jl + e_jl)/√((1+e_jj)(1+e_ll))` with `ρ` the parent correlation and
    `e_jl = (Q_jl(w) - Q_jl(1))/√(Q_jj(1) Q_ll(1))`.
-/
import SelfNormalized.Section812W3Ratio

open Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The multiplier-weighted column mean `m_j(w)`. -/
def wMean (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ := (∑ k, w k * dev x k j) / n

/-- The parent cross sums `Q⁰_jl = Σᵢ z_ij z_il`. -/
def Q0 (x : Rows n p) (j l : Fin p) : ℝ := ∑ i, dev x i j * dev x i l

/-- The resampled cross sums. -/
def Qw (x : Rows n p) (w : Vec n) (j l : Fin p) : ℝ :=
  ∑ i, dev (resample x w) i j * dev (resample x w) i l

theorem resample_eq_dev (x : Rows n p) (w : Vec n) (i : Fin n) (j : Fin p) :
    resample x w i j = w i * dev x i j := rfl

theorem dev_resample (x : Rows n p) (w : Vec n) (i : Fin n) (j : Fin p) :
    dev (resample x w) i j = w i * dev x i j - wMean x w j := by
  unfold dev wMean; simp only [resample_eq_dev]; rfl

theorem Q_resample (x : Rows n p) (w : Vec n) (j l : Fin p) (hn : 0 < n) :
    Qw x w j l = ∑ i, w i ^ 2 * (dev x i j * dev x i l) - n * (wMean x w j * wMean x w l) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : ∀ j, ∑ k, w k * dev x k j = n * wMean x w j := fun j => by
    unfold wMean; field_simp
  unfold Qw
  simp only [dev_resample]
  have e : ∀ i, (w i * dev x i j - wMean x w j) * (w i * dev x i l - wMean x w l) =
      w i ^ 2 * (dev x i j * dev x i l) - wMean x w l * (w i * dev x i j) -
        wMean x w j * (w i * dev x i l) + wMean x w j * wMean x w l := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Normalized deviation of the cross sums. -/
def eW (x : Rows n p) (w : Vec n) (j l : Fin p) : ℝ :=
  (Qw x w j l - Q0 x j l) / Real.sqrt (Q0 x j j * Q0 x l l)

/-- Parent correlation. -/
def rho0 (x : Rows n p) (j l : Fin p) : ℝ := Q0 x j l / Real.sqrt (Q0 x j j * Q0 x l l)

theorem Q0_self_nonneg (x : Rows n p) (j : Fin p) : 0 ≤ Q0 x j j :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem liftA_prod_sum (x : Rows n p) (w : Vec n) (j l : Fin p) :
    ∑ i, liftA (resample x w) id j i * liftA (resample x w) id l i =
      Qw x w j l / Real.sqrt (Qw x w j j * Qw x w l l) := by
  unfold liftA Qw
  simp only [id]
  have h : ∀ j, ∑ i, dev (resample x w) i j * dev (resample x w) i j =
      ∑ i, dev (resample x w) i j ^ 2 := fun j => by simp [sq]
  rw [h, h, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]

/-- **The resampled correlation in normalized form.** -/
theorem corr_resample_eq (x : Rows n p) (w : Vec n) (j l : Fin p)
    (hj : 0 < Q0 x j j) (hl : 0 < Q0 x l l) :
    Qw x w j l / Real.sqrt (Qw x w j j * Qw x w l l) =
      (rho0 x j l + eW x w j l) / Real.sqrt ((1 + eW x w j j) * (1 + eW x w l l)) := by
  have sjj : Real.sqrt (Q0 x j j * Q0 x j j) = Q0 x j j := Real.sqrt_mul_self hj.le
  have sll : Real.sqrt (Q0 x l l * Q0 x l l) = Q0 x l l := Real.sqrt_mul_self hl.le
  have hjl : 0 < Real.sqrt (Q0 x j j * Q0 x l l) := Real.sqrt_pos.mpr (mul_pos hj hl)
  unfold rho0 eW
  rw [sjj, sll]
  have e1 : 1 + (Qw x w j j - Q0 x j j) / Q0 x j j = Qw x w j j / Q0 x j j := by
    field_simp
  have e2 : 1 + (Qw x w l l - Q0 x l l) / Q0 x l l = Qw x w l l / Q0 x l l := by
    field_simp
  rw [e1, e2, ← add_div, add_sub_cancel]
  rw [show Qw x w j j / Q0 x j j * (Qw x w l l / Q0 x l l) =
      (Qw x w j j * Qw x w l l) / (Q0 x j j * Q0 x l l) by ring]
  rcases (mul_nonneg (show 0 ≤ Qw x w j j from Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (show 0 ≤ Qw x w l l from Finset.sum_nonneg fun i _ => mul_self_nonneg _)).eq_or_lt
    with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.sqrt_div' _ (mul_pos hj hl).le, div_div_div_cancel_right₀ hjl.ne']

end Section811
end OrdinaryWildThreeHalves
