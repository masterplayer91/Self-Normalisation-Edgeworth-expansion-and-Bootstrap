import DoubleDrawClean

/-! Deterministic estimates for a pair of arrays before recentering. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

structure RangeOK (n : ℕ) (t s A : ℝ) : Prop where
  hn : 0 < n
  ht : 1 ≤ t
  ts : 2000*t ≤ s
  spike : 10*s*sqrt n ≤ A
  cap : A ≤ n
  err : noiseSize n t ≤ n/8

variable {t s A : ℝ}
lemma RangeOK.r (H : RangeOK n t s A) : 1 ≤ sqrt n :=
  Real.one_le_sqrt.mpr (by exact_mod_cast H.hn)

lemma RangeOK.pa (H : RangeOK n t s A) : 10000*t ≤ A := by
  have ht := H.ht
  have hs := H.ts
  have hx := H.spike
  nlinarith [H.r,mul_nonneg (sub_nonneg.mpr H.r) (show 0≤s by linarith)]

lemma RangeOK.ap (H : RangeOK n t s A) : 0<A := by linarith [H.pa,H.ht]
lemma RangeOK.sp (H : RangeOK n t s A) : 0<s := by linarith [H.ts,H.ht]
lemma RangeOK.er (H : RangeOK n t s A) : noiseSize n t ≤ s*sqrt n := by
  unfold noiseSize
  exact mul_le_mul_of_nonneg_right (by linarith [H.ts,H.ht]) (by positivity)

def denom (v : Fin n → ℝ) := sqrt (∑ i, v i^2)
def offset (y : Fin n → ℝ) := (∑ i, y i)/(n:ℝ)
def adjusted (y z : Fin n → ℝ) := fun i => z i - offset y

lemma total_adj (hn : 0<n) (y z : Fin n → ℝ) :
    ∑ i, adjusted y z i = (∑ i, z i) - ∑ i, y i := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  simp [adjusted,offset,Finset.sum_sub_distrib,mul_div_cancel₀,nz]

lemma size_adj (hn : 0<n) (y : Fin n → ℝ) (c : ℝ)
    (h : |∑ i, y i| ≤ (n:ℝ)*c) : |offset y| ≤ c := by
  rw [offset,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ (by positivity : 0<(n:ℝ)),mul_comm]
  exact h

lemma root_upper (v : Fin n → ℝ) (hp : 0<s) (h : |∑ i, v i| ≤ s * denom v) :
    |columnRoot v| ≤ s := by
  change |(∑ i,v i) / denom v| ≤ s
  rw [abs_div,abs_of_nonneg (show 0 ≤ denom v from sqrt_nonneg _)]
  by_cases e : denom v = 0
  · simp [e,hp.le]
  exact (div_le_iff₀ (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm e))).mpr h

lemma root_lower (v : Fin n → ℝ) (hp : 0<s) (h : s * denom v < |∑ i, v i|) :
    s < |columnRoot v| := by
  have hd : 0 < ∑ i, v i ^ 2 := by
    by_contra! hz
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (v i))).mp
      (le_antisymm hz (Finset.sum_nonneg (fun i _ => sq_nonneg (v i))))
    have d : ∀ i, v i = 0 := by simpa using z
    have := (mul_nonneg hp.le (show 0 ≤ denom v from sqrt_nonneg _)).trans_lt h
    simp [d] at this
  rw [columnRoot,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (lt_div_iff₀ (sqrt_pos.mpr hd)).mpr h

lemma upper_norm (y z : Fin n → ℝ) (hy : |offset y| ≤ 2)
    (hz : ∑ i, z i^2 ≤ 2*(n:ℝ)) : denom (adjusted y z) ≤ 4*sqrt n := by
  have ho := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ho
  have h : ∑ i, adjusted y z i ^ 2 ≤ ∑ i, (2*z i^2+8) := by
    apply Finset.sum_le_sum
    intro i _
    unfold adjusted
    nlinarith [sq_nonneg (z i + offset y)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  apply (sqrt_le_iff).mpr
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

lemma lower_norm (y z : Fin n → ℝ) (hy : |offset y| ≤ 1/8)
    (hz : 3*(n:ℝ)/4 ≤ ∑ i, z i^2) : sqrt n / 2 ≤ denom (adjusted y z) := by
  have ho := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ho
  have h : ∑ i, z i^2 ≤ ∑ i, (2*(adjusted y z i)^2+1/8) := by
    apply Finset.sum_le_sum
    intro i _
    unfold adjusted
    nlinarith [sq_nonneg (z i - 2*offset y)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  apply (le_sqrt (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma close_sum (x y : Fin n → ℝ) (u v : ℝ)
    (h : |∑ i, x i| ≤ u) (k : |∑ i, y i| ≤ v) :
    |∑ i, (x i + y i)| ≤ u+v := by
  rw [Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem outer_big (H : RangeOK n t s A) (x v : Fin n → ℝ) (f g : Pick n)
    (h : Clean t x f g) (hv : |∑ i, v i| = A) (miss : ∀ k, v (f k)=0) :
    s < |columnRoot (adjusted (fun i => x i + v i) (fun i => x (f i)+v (f i)))| := by
  simp only [miss,add_zero]
  let y := fun i => x i + v i
  have hy : |offset y| ≤ 2 := by
    apply size_adj H.hn
    exact (close_sum x v _ _ h.orig.linear hv.le).trans
      (by linarith [H.cap,H.err,Nat.cast_nonneg (α:=ℝ) n])
  have hz : ∑ i, (x (f i))^2 ≤ 2*(n:ℝ) := by
    linarith [(abs_le.mp h.first.quadratic).2,H.err,Nat.cast_nonneg (α:=ℝ) n]
  apply root_lower _ H.sp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upper_norm y (x ∘ f) hy hz) H.sp.le) ?_
  rw [total_adj H.hn]
  rw [Finset.sum_add_distrib]
  have tr := abs_sub_le (∑ i, v i) ((∑ i, x (f i)) - ∑ i,x i) 0
  rw [sub_zero,sub_zero,hv,abs_sub_comm] at tr
  have tr' := abs_sub (∑ i,x (f i)) (∑ i,x i)
  have he : |∑ i,x i| ≤ noiseSize n t := h.orig.linear
  rw [show (∑ i, x (f i)) - ((∑ i,x i) + ∑ i,v i) =
    (∑ i, x (f i)) - (∑ i,x i) - ∑ i,v i by ring]
  have ps := mul_pos H.sp (show 0<sqrt n by linarith [H.r])
  linarith [h.first.linear,H.er,H.spike]

theorem inner_clean (H : RangeOK n t s A) (x : Fin n → ℝ) (f g : Pick n)
    (h : Clean t x f g) :
    |columnRoot (adjusted (x ∘ f) (x ∘ (f ∘ g)))| ≤ s := by
  have hy : |offset (x ∘ f)| ≤ 1/8 := size_adj H.hn _ _
    (h.first.linear.trans (by linarith [H.err]))
  have hz : 3*(n:ℝ)/4 ≤ ∑ i, (x ((f ∘ g) i))^2 := by
    linarith [(abs_le.mp h.second.quadratic).1,H.err,Nat.cast_nonneg (α:=ℝ) n]
  apply root_upper _ H.sp
  rw [total_adj H.hn]
  refine le_trans (abs_sub _ _) (le_trans (add_le_add h.second.linear h.first.linear) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_norm _ _ hy hz) H.sp.le)
  unfold noiseSize
  nlinarith [mul_le_mul_of_nonneg_right H.ts (sqrt_nonneg n),
    mul_nonneg (show 0≤t by linarith [H.ht]) (sqrt_nonneg n)]
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.outer_big
#print axioms SelfNormalized.PrepivotFailure.inner_clean
