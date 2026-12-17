import EndpointTaylor
import Mathlib.Analysis.Calculus.Taylor

/-! Apply the actual one-variable Taylor theorem on a row path.
Only a derivative bound on the clipped cube is needed at the highest order.
The lower-order polynomial is always integrated under the original row law. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments OperatorCylinder MeasureTheory Real Finset Set
open scoped BigOperators

def pathCoeff {p : ℕ} (F : Vec p → ℝ → ℝ) (n r : ℕ) (x : Vec p) :=
  (r.factorial:ℝ)⁻¹ * iteratedDerivWithin r (F x) (Icc 0 (stepSize n)) 0

def pathError {p : ℕ} (F : Vec p → ℝ → ℝ) (n l : ℕ) (x : Vec p) :=
  F (cutVec (√(n:ℝ)) x) (stepSize n) -
    ∑ r ∈ range (l+1), stepSize n ^ r * pathCoeff F n r x

structure PathBounds {p : ℕ} (F : Vec p → ℝ → ℝ) (n l : ℕ) (K : ℝ) : Prop where
  measurable : Measurable (fun x => F x (stepSize n))
  coefficients : ∀ r, Measurable (pathCoeff F n r)
  lower : ∀ r < l+1, ∀ x, |pathCoeff F n r x| ≤ K * size x ^ r
  smooth : ∀ x, ‖x‖ ≤ √(n:ℝ) → ContDiffOn ℝ (l+1) (F x) (Icc 0 (stepSize n))
  highest : ∀ x, ‖x‖ ≤ √(n:ℝ) → ∀ t ∈ Icc 0 (stepSize n),
    ‖iteratedDerivWithin (l+1) (F x) (Icc 0 (stepSize n)) t‖ ≤ K * size x ^ (l+1)

theorem path_remainder {n p l : ℕ} {q K M : ℝ} (hn : 0 < n)
    (lo : (l:ℝ) ≤ q) (hi : q ≤ (l:ℝ)+1) (kn : 0 ≤ K)
    (P : RowLaw p) (mom : momentBound P q M) (F : Vec p → ℝ → ℝ)
    (bounds : PathBounds F n l K) :
    Integrable (pathError F n l) (P : Measure (Vec p)) ∧
    |∫ x, pathError F n l x ∂(P : Measure (Vec p))| ≤
      (1+2*((l+1:ℕ):ℝ))*K*(stepSize n)^q*(1+p*M) := by
  have q0 := (Nat.cast_nonneg l).trans lo
  apply restore_row hn q0 (by push_cast; linarith : ((l+1:ℕ):ℝ)-1 ≤ q)
    (by push_cast; linarith) kn P mom (fun x => F x (stepSize n))
    (pathCoeff F n) bounds.measurable bounds.coefficients bounds.lower
  intro x hx
  have h0 : 0 ≤ stepSize n := by unfold stepSize; positivity
  have h := taylor_mean_remainder_bound (f:=F x) (n:=l) h0 (bounds.smooth x hx)
    (right_mem_Icc.mpr h0) (bounds.highest x hx)
  rw [Real.norm_eq_abs, taylor_within_apply, sub_zero] at h
  have eq : (∑ r ∈ range (l+1), ((r.factorial:ℝ)⁻¹ * stepSize n ^ r) •
      iteratedDerivWithin r (F x) (Icc 0 (stepSize n)) 0) =
      ∑ r ∈ range (l+1), stepSize n ^ r * pathCoeff F n r x := by
    apply sum_congr rfl; intro r _
    rw [smul_eq_mul, pathCoeff]; ring
  rw [eq] at h
  have fact : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
  have sx := size_pos x
  exact h.trans ((div_le_self (by positivity) fact).trans_eq (by rw [mul_pow]; ring))

theorem endpoint_path {n p s : ℕ} {δ K M : ℝ} (hn : 0 < n)
    (dp : 0 < δ) (d1 : δ ≤ 1) (kn : 0 ≤ K)
    (P : RowLaw p) (mom : momentBound P (s+1+δ) M) (F : Vec p → ℝ → ℝ)
    (bounds : PathBounds F n (s+1) K) :
    (n:ℝ) * |∫ x, pathError F n (s+1) x ∂(P : Measure (Vec p))| ≤
      ((1+2*((s+2:ℕ):ℝ))*K*(1+p*M)) / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have pth := (path_remainder hn (by push_cast; linarith : ((s+1:ℕ):ℝ) ≤ (s:ℝ)+1+δ)
    (by push_cast; linarith) kn P mom F bounds).2
  have hid : (n:ℝ) * (stepSize n)^((s:ℝ)+1+δ) = 1 / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
    rw [stepSize, inv_rpow (sqrt_nonneg _), ← rpow_neg (sqrt_nonneg _), truncation_identity hn]
    congr 3; ring
  apply (mul_le_mul_of_nonneg_left pth (Nat.cast_nonneg n)).trans_eq
  rw [show ∀ a c d : ℝ, (n:ℝ)*(a*c*d) = a*d*((n:ℝ)*c) by intros; ring, hid]
  ring

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.endpoint_path
