import DilationExact
/-! Newton interpolation with the exact binomial weights. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Dilation
open Specification Experiments RowCoefficient MeasureTheory Real Filter Finset
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ : ℝ}

def newton (a : ℕ → ℝ) (d i : ℕ) : ℝ :=
  ∑ r ∈ range d, (i.choose r:ℝ) * fd a r 0

theorem newton_step (a : ℕ → ℝ) (d i : ℕ) :
    newton a (d+1) (i+1) - newton a (d+1) i =
    newton (fun j => a (j+1) - a j) d i := by
  unfold newton
  rw [sum_range_succ',sum_range_succ' (fun r => (i.choose r:ℝ) * fd a r 0)]
  simp only [Nat.choose_zero_right, add_sub_add_right_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_succ_succ,Nat.cast_add,fd_step]
  ring

theorem newton_zero (a : ℕ → ℝ) (d : ℕ) : newton a (d+1) 0 = a 0 := by
  unfold newton
  rw [sum_range_succ']
  simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _),fd]

theorem newton_fd (a : ℕ → ℝ) (r d i : ℕ) :
    fd (newton a (d+r)) r i = newton (fd a r) d i := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc,fd_step]
    simp only [newton_step]
    rw [ih]
    have e : fd (fun j => a (j+1) - a j) r = fd a (r+1) := funext fun j => (fd_step a r j).symm
    rw [e]

theorem newton_error {E : ℝ} (ep : 0 ≤ E) (a : ℕ → ℝ)
    (last : ∀ i, i+s ≤ n → (n:ℝ)^s * |fd a s i| ≤ E) :
    |a n - newton a s n| ≤ ((s:ℝ)+1)*E := by
  apply descend (n:=n) (m:=s) ep (fun j => a j - newton a s j)
  · intro r hr
    have e := newton_fd a r (s-r-1+1) 0
    rw [show s-r-1+1+r=s by omega,newton_zero] at e
    rw [fd_sub,e,sub_self,abs_zero,mul_zero]
    exact ep
  · intro i hi
    have e := newton_fd a s 0 i
    rw [zero_add] at e
    rw [fd_sub,e,show newton (fd a s) 0 i = 0 by simp [newton],sub_zero]
    exact last i hi

def tail (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (s n : ℕ) :=
  ∑ j ∈ range (s-2), (n.choose (j+2):ℝ) * fd (actual P A B n) (j+2) 0

theorem newton_split (ss : 2 ≤ s) (hn : 0 < n) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) :
    newton (actual P A B n) s n =
      gaussianBoundary A B 0 + (n:ℝ)*fd (actual P A B n) 1 0 + tail P A B s n := by
  have e : actual P A B n 0 = gaussianBoundary A B 0 := stage_zero hn _ A B
  unfold newton tail
  conv_lhs => arg 1; rw [show s=s-2+1+1 by omega]
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.zero_add,Nat.choose_one_right,
    show fd (actual P A B n) 0 0 = gaussianBoundary A B 0 from e]
  ring

theorem clipped_newton (hn : 0 < n) {q C : ℝ} (q0 : 0 ≤ q) (hi : q ≤ (s+2:ℕ)) (cn : 0 ≤ C)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (mom : momentBound P q M)
    {B : Set (Vec p)} (rect : isRectangle B) (mixed : MixedRows P A B s n C) :
    |rectangleMass P n B - newton (actual P A B n) s n| ≤
      ((p:ℝ)*M + ((s:ℝ)+1)*C) / (n:ℝ)^((q-2)/2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let R := 1 / (n:ℝ)^((q-2)/2)
  have r0 : 0 < R := by unfold R; positivity
  have last (i : ℕ) (hi' : i+s ≤ n) : (n:ℝ)^s * |fd (actual P A B n) s i| ≤ C*R := by
    calc
      _ ≤ (n:ℝ)^s * (C * (stepSize n)^(3*s)) :=
        mul_le_mul_of_nonneg_left (mixed i hi') (by positivity)
      _ = C * ((n:ℝ)^s * (stepSize n)^(3*s)) := by ring
      _ ≤ C*R := mul_le_mul_of_nonneg_left (high_difference_budget hn hi (le_refl s)) cn
  have comp := newton_error (by positivity) (actual P A B n) last
  have e : actual P A B n n = rectangleMass (clippedLaw P (√(n:ℝ))) n B := stage_last _ A rect
  rw [e] at comp
  have del := clip_rectangle n P q0 (sqrt_pos_of_pos np) mom rect
  rw [truncation_identity hn] at del
  exact (abs_sub_le _ _ _).trans ((add_le_add del comp).trans_eq (by dsimp [R]; ring))

end SelfNormalized.FixedEndpoint.Dilation
#print axioms SelfNormalized.FixedEndpoint.Dilation.clipped_newton
