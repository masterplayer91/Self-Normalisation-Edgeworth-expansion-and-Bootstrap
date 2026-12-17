/-
  Half-width expectations for the observable monomials of order at most three.
  The norm of a linear combination uses coefficient mass, with no factor p.
-/
import SelfNormalized.Section816Means

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B : ℝ}

def popTriple (P : ProbabilityMeasure (Vec p)) (j l r : Fin p) : ℝ :=
  ∫ y, y j * y l * y r ∂(P : Measure (Vec p))

theorem fourth_mean (d : dataClass P M κ K) (j : Fin p) :
    MeanLe (P : Measure (Vec p)) (fun y => y j ^ 4) M :=
  ⟨(d.1 j).2.2.1, (d.1 j).2.2.2⟩

theorem rowMoment_sq (d : dataClass P M κ K) (j : Fin p) :
    RowMoment P (fun y => y j ^ 2) 1 M := by
  refine ⟨by fun_prop, (d.1 j).2.1, ?_⟩
  simp only [← pow_mul, show (2:ℕ) * 2 = 4 by decide]
  exact fourth_mean d j

theorem rowMoment_coord (d : dataClass P M κ K) (j : Fin p) :
    RowMoment P (fun y => y j) 0 1 :=
  ⟨measurable_pi_apply _, (d.1 j).1, ⟨(rowMoment_sq d j).integrable, (d.1 j).2.1.le⟩⟩

theorem rowMoment_pair (d : dataClass P M κ K) (j l : Fin p) :
    RowMoment P (fun y => y j * y l) (correl P j l) M := by
  refine ⟨by fun_prop, rfl, ?_⟩
  have z := ((fourth_mean d j).add (fourth_mean d l)).div (by norm_num : (0:ℝ) ≤ 2)
  refine (z.enlarge (show (M + M) / 2 ≤ M by linarith)).dominated (by fun_prop)
    (fun _ => sq_nonneg _) (fun y => ?_)
  nlinarith only [sq_nonneg (y j ^ 2 - y l ^ 2)]

theorem rowMoment_triple (d : Section811.dataClass6 P M κ K M₆) (j l r : Fin p) :
    RowMoment P (fun y => y j * y l * y r) (popTriple P j l r) M₆ := by
  refine ⟨by fun_prop, rfl, ?_⟩
  have six (i : Fin p) : MeanLe (P : Measure (Vec p)) (fun y => y i ^ 6) M₆ :=
    ⟨(d.2 i).1, (d.2 i).2⟩
  have z := (((six j).add (six l)).add (six r)).div (by norm_num : (0:ℝ) ≤ 3)
  refine (z.enlarge (show (M₆ + M₆ + M₆) / 3 ≤ M₆ by linarith)).dominated (by fun_prop)
    (fun _ => sq_nonneg _) (fun y => ?_)
  have pos : 0 ≤ (y j ^ 2 + y l ^ 2 + y r ^ 2) *
      ((y j ^ 2 - y l ^ 2) ^ 2 + (y l ^ 2 - y r ^ 2) ^ 2 + (y r ^ 2 - y j ^ 2) ^ 2) := by
    positivity
  linarith only [pos]

theorem popTriple_abs (d : Section811.dataClass6 P M κ K M₆) (j l r : Fin p) :
    |popTriple P j l r| ≤ sqrt M₆ := by
  have h := rowMoment_triple d j l r
  exact abs_integral_le_integral_abs.trans (h.sq.abs_of_sq h.meas).le

/-- Deterministic price with no count of monomials beyond the displayed weights. -/
def AvgW.halfPrice (W : AvgW p) (M M₆ D : ℝ) : ℝ :=
  (∑ j, ∑ l, ∑ r, W.w3 j l r * sqrt (D * M₆)) +
    (∑ j, ∑ l, W.w2 j l * sqrt (D * M)) +
    (∑ j, W.wq j * sqrt (D * M)) + (∑ j, W.w1 j * sqrt (D * 1))

/-- Applies in particular with `HalfLaw.base` and `HalfLaw.rowG_tilt`. -/
theorem AvgW.half_mean (d : Section811.dataClass6 P M κ K M₆) (h : HalfLaw P Q A B)
    (hk : k ≤ N) {W : AvgW p} (hw : W.Nonneg) :
    MeanLe (sample Q k) (W.half (N := N) (popTriple P) (correl P))
      (W.halfPrice M M₆ (halfCost N A B)) := by
  unfold half halfPrice
  refine MeanLe.add (MeanLe.add (MeanLe.add ?_ ?_) ?_) ?_
  · exact MeanLe.sum univ fun j _ => MeanLe.sum univ fun l _ => MeanLe.sum univ fun r _ =>
      (h.cSum_abs (rowMoment_triple d j l r) hk).scale (hw.1 j l r)
  · exact MeanLe.sum univ fun j _ => MeanLe.sum univ fun l _ =>
      (h.cSum_abs (rowMoment_pair d.1 j l) hk).scale (hw.2.1 j l)
  · exact MeanLe.sum univ fun j _ =>
      (h.cSum_abs (rowMoment_sq d.1 j) hk).scale (hw.2.2.1 j)
  · exact MeanLe.sum univ fun j _ =>
      (h.cSum_abs (rowMoment_coord d.1 j) hk).scale (hw.2.2.2 j)

variable {ι : Type*} [Fintype ι] {ψ : ι → Vec p → ℝ} {μ w F : ι → ℝ}

theorem absHalf_mean (h : HalfLaw P Q A B) (hk : k ≤ N)
    (hr : ∀ i, RowMoment P (ψ i) (μ i) (F i)) (hw : ∀ i, 0 ≤ w i) :
    MeanLe (sample Q k) (absHalf N ψ μ w)
      (∑ i, w i * sqrt (halfCost N A B * F i)) :=
  MeanLe.sum univ fun i _ => (h.cSum_abs (hr i) hk).scale (hw i)

theorem sqHalf_mean (h : HalfLaw P Q A B) (hk : k ≤ N)
    (hr : ∀ i, RowMoment P (ψ i) (μ i) (F i)) (hw : ∀ i, 0 ≤ w i) :
    MeanLe (sample Q k) (sqHalf N ψ μ w)
      (∑ i, w i * (2 * (halfCost N A B * F i))) :=
  MeanLe.sum univ fun i _ => ((h.cSum_square (hr i) hk).scale two_pos.le).scale (hw i)

theorem HalfLaw.rowSum (h : HalfLaw P Q A B) {u : Vec p → ℝ} {c : ℝ}
    (hu : MeanLe (P : Measure (Vec p)) u c) (un : ∀ y, 0 ≤ u y) :
    MeanLe (sample Q k) (fun a => ∑ i, u (a i)) (k * (A * c)) := by
  have z := h.transfer hu un
  refine ⟨rowSum_integrable Q z.integrable, ?_⟩
  rw [rowSum_mean Q z.integrable]
  exact mul_le_mul_of_nonneg_left z.le (Nat.cast_nonneg _)

/-- The weighted Cauchy inequality is used before taking expectations. -/
theorem linear_sq_le (c v : ι → ℝ) :
    (∑ i, c i * v i) ^ 2 ≤ (∑ i, |c i|) * ∑ i, |c i| * v i ^ 2 := by
  have h := Finset.abs_sum_le_sum_abs (fun i => c i * v i) univ
  simp only [abs_mul] at h
  rw [← sq_abs (∑ i, c i * v i)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  have hp := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => sqrt |c i|)
    (fun i => sqrt |c i| * |v i|)
  simpa only [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), mul_pow,
    Real.sq_sqrt (abs_nonneg _), sq_abs] using hp

theorem RowMoment.linear (hr : ∀ i, RowMoment P (ψ i) 0 (F i)) (c : ι → ℝ) :
    RowMoment P (fun y => ∑ i, c i * ψ i y) 0 ((∑ i, |c i|) * ∑ i, |c i| * F i) := by
  have m : Measurable fun y => ∑ i, c i * ψ i y :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hr i).meas
  refine ⟨m, ?_, ?_⟩
  · rw [integral_finset_sum _ fun i _ => (hr i).integrable.const_mul (c i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hr i).mean, mul_zero]
  · have z := MeanLe.sum univ fun i _ => (hr i).sq.scale (abs_nonneg (c i))
    exact (z.scale (Finset.sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (c i))).dominated
      (m.pow_const 2) (fun _ => sq_nonneg _) (fun y => linear_sq_le c (fun i => ψ i y))

theorem RowMoment.div {u : Vec p → ℝ} {C : ℝ} (hu : RowMoment P u 0 C) (t : ℝ) :
    RowMoment P (fun y => u y / t) 0 (C / t ^ 2) := by
  refine ⟨hu.meas.div_const _, ?_, ?_⟩
  · rw [integral_div, hu.mean, zero_div]
  · simp_rw [div_pow]
    exact hu.sq.div (sq_nonneg _)

/-- The shifted row in `outer_w3_generic` is centred, with an explicit L² cost. -/
theorem linPhi_moment (hr : ∀ i, RowMoment P (ψ i) (μ i) (F i)) (c : ι → ℝ) (N : ℕ) :
    RowMoment P (linPhi N ψ μ c) 0 (((∑ i, |c i|) * ∑ i, |c i| * F i) / N) := by
  have z := (RowMoment.linear (fun i => (hr i).center) c).div (sqrt (N : ℝ))
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at z
  exact z

end OrdinaryWildThreeHalves.Section813
