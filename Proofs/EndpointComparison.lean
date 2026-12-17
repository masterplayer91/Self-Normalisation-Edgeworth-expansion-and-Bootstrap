import EndpointJet
/-! Fixed-sample reduction at the endpoint moment. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient Real Filter MeasureTheory
open scoped BigOperators Topology

def stepSize (n : ℕ) : ℝ := (√(n:ℝ))⁻¹

theorem h_pair {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n:ℝ)^r * (stepSize n)^(2*r) = 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [pow_mul, ← mul_pow, stepSize, inv_pow, sq_sqrt np.le, mul_inv_cancel₀ np.ne', one_pow]

theorem truncation_identity {n : ℕ} (hn : 0 < n) (q : ℝ) :
    (n:ℝ) * (√(n:ℝ))^(-q) = 1 / (n:ℝ)^((q-2)/2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [one_div, ← rpow_neg np.le, sqrt_eq_rpow, ← rpow_mul np.le]
  conv_lhs => lhs; rw [← rpow_one (n:ℝ)]
  rw [← rpow_add np]
  congr 1; ring

theorem step_le_one {n : ℕ} (hn : 0 < n) : stepSize n ≤ 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hn'
  exact inv_le_one_of_one_le₀ hs

/-- The two terms account for one q-order row remainder and for the omitted
terms of excess at least s, respectively. -/
def rowBudget (s n r : ℕ) (q : ℝ) : ℝ :=
  (stepSize n)^q * (stepSize n)^(3*(r-1)) + (stepSize n)^(s+2*r)

theorem initial_budget {s n r : ℕ} {q : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hi : q ≤ (s+2:ℕ)) :
    (n:ℝ)^r * rowBudget s n r q ≤ 2 * (1 / (n:ℝ)^((q-2)/2)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < stepSize n := by unfold stepSize; positivity
  have qid : (n:ℝ) * (stepSize n)^q = 1 / (n:ℝ)^((q-2)/2) := by
    rw [stepSize, inv_rpow (sqrt_nonneg _), ← rpow_neg (sqrt_nonneg _), truncation_identity hn]
  have hq : (stepSize n)^s ≤ 1 / (n:ℝ)^((q-2)/2) := by
    have h := high_difference_budget hn hi (le_refl s)
    change (n:ℝ)^s * (stepSize n)^(3*s) ≤ _ at h
    rwa [show 3*s = 2*s+s by omega, pow_add, ← mul_assoc, h_pair hn, one_mul] at h
  rw [rowBudget, mul_add, two_mul (1 / (n:ℝ)^((q-2)/2))]
  apply add_le_add
  · calc
      _ ≤ (n:ℝ)^r * ((stepSize n)^q * (stepSize n)^(2*(r-1))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one h0.le (step_le_one hn) (by omega))
          (by positivity)) (by positivity)
      _ = ((n:ℝ) * (stepSize n)^q) * ((n:ℝ)^(r-1)*(stepSize n)^(2*(r-1))) := by
        conv_lhs => lhs; rw [show r=r-1+1 by omega, pow_succ]
        ring
      _ = _ := by rw [h_pair hn, mul_one, qid]
  · rw [add_comm s, pow_add, ← mul_assoc, h_pair hn, one_mul]
    exact hq

def actual {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (n : ℕ) : ℕ → ℝ :=
  stage (clippedLaw P (√(n:ℝ))) A B n

/-- Only r=1,...,s-1 and the first r rows enter these comparisons.
In the intended large-n regime n ≥ 2s, at least half the rows are Gaussian. -/
def InitialRows {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n : ℕ) (q C : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r < s →
    |fd (actual P A B n) r 0 - fd (jetPath P A B s n) r 0| ≤ C * rowBudget s n r q

/-- This estimate has no Edgeworth coefficients. It controls the effect of
applying s signed row differences to the remaining mixed sample. -/
def MixedRows {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, i+s ≤ n → |fd (actual P A B n) s i| ≤ C * (stepSize n)^(3*s)

theorem compare_rows {p s n : ℕ} {q M C : ℝ}
    (ss : 2 ≤ s) (hn : 0 < n) (q0 : 0 ≤ q) (hi : q ≤ (s+2:ℕ)) (cn : 0 ≤ C)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (mom : momentBound P q M) {B : Set (Vec p)} (rect : isRectangle B)
    (init : InitialRows P A B s n q C) (mixed : MixedRows P A B s n C) :
    |rectangleMass P n B - expansion P A B s n| ≤
      ((p:ℝ)*M + ((s:ℝ)+1)*(2*C)) / (n:ℝ)^((q-2)/2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let R := 1 / (n:ℝ)^((q-2)/2)
  have r0 : 0 < R := by unfold R; positivity
  let a := actual P A B n
  let g := jetPath P A B s n
  have zero : a 0 = g 0 := (stage_zero hn _ A B).trans (jetPath_zero P A B s n).symm
  have left (r : ℕ) (hr : r < s) :
      (n:ℝ)^r * |fd (fun j => a j - g j) r 0| ≤ 2*C*R := by
    rw [fd_sub]
    by_cases h : r = 0
    · simp only [h, fd, zero, sub_self, abs_zero, mul_zero]; positivity
    have h' : 0 < r := Nat.pos_of_ne_zero h
    calc
      _ ≤ (n:ℝ)^r * (C * rowBudget s n r q) :=
        mul_le_mul_of_nonneg_left (init r h' hr) (by positivity)
      _ = C * ((n:ℝ)^r * rowBudget s n r q) := by ring
      _ ≤ C * (2*R) := mul_le_mul_of_nonneg_left (initial_budget hn h' hi) cn
      _ = _ := by ring
  have right (i : ℕ) (hi' : i+s ≤ n) :
      (n:ℝ)^s * |fd (fun j => a j - g j) s i| ≤ 2*C*R := by
    have pol : fd g s i = 0 := jetPath_degree (by omega) P A B n i
    rw [fd_sub, pol, sub_zero]
    calc
      _ ≤ (n:ℝ)^s * (C * (stepSize n)^(3*s)) :=
        mul_le_mul_of_nonneg_left (mixed i hi') (by positivity)
      _ = C * ((n:ℝ)^s * (stepSize n)^(3*s)) := by ring
      _ ≤ C*R := mul_le_mul_of_nonneg_left (high_difference_budget hn hi (le_refl s)) cn
      _ ≤ _ := by nlinarith
  have comp := descend (show 0 ≤ 2*C*R by positivity) (fun j => a j - g j) left right
  have aeq : a n = rectangleMass (clippedLaw P (√(n:ℝ))) n B := stage_last _ A rect
  have geq : g n = expansion P A B s n := jetPath_last hn P A B s
  dsimp only at comp
  rw [aeq, geq] at comp
  have del := clip_rectangle n P q0 (sqrt_pos_of_pos np) mom rect
  rw [truncation_identity hn] at del
  apply (abs_sub_le _ (rectangleMass (clippedLaw P (√(n:ℝ))) n B) _).trans
  exact (add_le_add del comp).trans_eq (by dsimp [R]; ring)

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.compare_rows
