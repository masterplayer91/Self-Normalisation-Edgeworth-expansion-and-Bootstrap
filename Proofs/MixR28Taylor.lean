import MixR28Regular
/-! A deterministic Taylor estimate in two separate scales. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

open Set (Icc)

theorem segment_bound {h C : ℝ} {f g : ℝ → ℝ} (hp : 0 ≤ h)
    (der : ∀ t : ℝ, HasDerivAt f (g t) t) (bd : ∀ t ∈ Icc 0 h, |g t| ≤ C) :
    |f h - f 0| ≤ C * h := by
  have u := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (C:=C) (fun t _ => (der t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact bd t ht)
    (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp] using u

theorem along (d : Differentiable ℝ F) (x v : State p) (t : ℝ) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (dir F v (x+t • v)) t := by
  have dt : HasDerivAt (fun t : ℝ => x+t • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (d (x+t • v)).hasFDerivAt.comp_hasDerivAt t dt

theorem first {h : ℝ} (hp : 0 ≤ h) (reg : Reg (k+1) C F) (x v : State p) :
    |F (x+h • v) - F x| ≤ C*‖v‖*h := by
  simpa using segment_bound hp (along reg.diff x v)
    (fun t _ => (reg.next v).bound (x+t • v))

theorem second {h : ℝ} (hp : 0 ≤ h) (reg : Reg (k+2) C F) (x v : State p) :
    |F (x+h • v) - F x - h*dir F v x| ≤ C*‖v‖^2*h^2 := by
  let f := fun t : ℝ => F (x+t • v) - t*dir F v x
  let g := fun t : ℝ => dir F v (x+t • v) - dir F v x
  have der (t : ℝ) : HasDerivAt f (g t) t := by
    simpa [f,g] using (along reg.diff x v t).sub ((hasDerivAt_id' t).mul_const (dir F v x))
  have cn := reg.nonneg
  have b (t : ℝ) (ht : t ∈ Icc 0 h) : |g t| ≤ C*‖v‖*‖v‖*h :=
    (first ht.1 (reg.next v) x v).trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have a := segment_bound hp der b
  simp only [f,zero_smul,add_zero,zero_mul,sub_zero] at a
  rw [sub_right_comm]
  exact a.trans_eq (by ring)

theorem third {h : ℝ} (hp : 0 ≤ h) (reg : Reg (k+3) C F) (x v : State p) :
    |F (x+h • v) - F x - h*dir F v x - h^2/2*dir (dir F v) v x| ≤ C*‖v‖^3*h^3 := by
  let f := fun t : ℝ => F (x+t • v) - t*dir F v x - t^2/2*dir (dir F v) v x
  let g := fun t : ℝ => dir F v (x+t • v) - dir F v x - t*dir (dir F v) v x
  have der (t : ℝ) : HasDerivAt f (g t) t := by
    have d2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      norm_num
    simpa [f,g] using ((along reg.diff x v t).sub
      ((hasDerivAt_id' t).mul_const (dir F v x))).sub (d2.mul_const (dir (dir F v) v x))
  have cn := reg.nonneg
  have b (t : ℝ) (ht : t ∈ Icc 0 h) : |g t| ≤ C*‖v‖*‖v‖^2*h^2 :=
    (second ht.1 (reg.next v) x v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity))
  have a := segment_bound hp der b
  simp [f] at a
  rw [sub_right_comm (F _) (F x), sub_right_comm _ (F x)]
  exact a.trans_eq (by ring)

def horiz (z : Vec p) : State p := (z,0)
def vert (z : Vec p) : State p := (0,z)

def poly (F : State p → ℝ) (x : State p) (h : ℝ) (v w : State p) : ℝ :=
  F x + h*dir F v x + h^2*dir F w x + h^2/2*dir (dir F v) v x

theorem joint {h z : ℝ} (hp : 0 ≤ h) (hz : 0 ≤ z) (small : h*z ≤ 1)
    (reg : Reg (k+3) C F) (x v w : State p) (vv : ‖v‖ ≤ z) (ww : ‖w‖ ≤ z^2) :
    |F (x + (h • v + h^2 • w)) - poly F x h v w| ≤ (3*C)*h^3*z^3 := by
  have cn := reg.nonneg
  let T := C*h^3*z^3
  have b1 : |F (x+h • v) - F x - h*dir F v x - h^2/2*dir (dir F v) v x| ≤ T :=
    (third hp reg x v).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) vv 3) cn)
      (pow_nonneg hp _)).trans_eq (by unfold T; ring))
  have b2 : |F (x+h • v+h^2 • w) - F (x+h • v) - h^2*dir F w (x+h • v)| ≤ T := by
    apply (second (sq_nonneg h) reg (x+h • v) w).trans
    calc
      _ ≤ C*(z^2)^2*(h^2)^2 := by gcongr
      _ = T*(h*z) := by unfold T; ring
      _ ≤ T := mul_le_of_le_one_right (by unfold T; positivity) small
  have b3 : |h^2*(dir F w (x+h • v) - dir F w x)| ≤ T := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (first hp (reg.next w) x v) (sq_nonneg h)).trans
    calc
      _ ≤ h^2*(C*z^2*z*h) := by gcongr
      _ = T := by unfold T; ring
  rw [← add_assoc]
  refine (le_of_eq (congrArg abs (show _ =
    (F (x+h • v) - F x - h*dir F v x - h^2/2*dir (dir F v) v x) +
    (F (x+h • v+h^2 • w) - F (x+h • v) - h^2*dir F w (x+h • v)) +
    h^2*(dir F w (x+h • v) - dir F w x) by unfold poly; ring))).trans ?_
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add b1 b2)) b3).trans_eq
    (by unfold T; ring))

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.joint
