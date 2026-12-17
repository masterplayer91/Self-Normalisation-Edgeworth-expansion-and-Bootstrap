import MixR28Taylor
/-! Data clipping and large Gaussian switches cost only the cubic moment. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

theorem rough {h z : ℝ} (hp : 0 ≤ h) (hz : 0 ≤ z) (large : 1 ≤ h*z)
    (reg : Reg (k+3) C F) (x y v w : State p) (vv : ‖v‖ ≤ z) (ww : ‖w‖ ≤ z^2) :
    |F y - poly F x h v w| ≤ (5*C)*h^3*z^3 := by
  have cn := reg.nonneg
  let T := C*(h*z)^3
  have t1 : C ≤ T := le_mul_of_one_le_right cn (one_le_pow₀ large)
  have t2 : C*(h*z) ≤ T := by
    conv_lhs => rhs; rw [← pow_one (h*z)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large (by decide : 1 ≤ 3)) cn
  have t3 : C*(h*z)^2 ≤ T :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large (by decide : 2 ≤ 3)) cn
  have l : |h*dir F v x| ≤ T := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left ((reg.next v).bound x) hp).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vv cn) hp).trans
        ((le_of_eq (by ring : h*(C*z) = C*(h*z))).trans t2))
  have b : |h^2*dir F w x| ≤ T := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ((reg.next w).bound x) (sq_nonneg h)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ww cn) (sq_nonneg h)).trans
    exact (le_of_eq (by ring : h^2*(C*z^2) = C*(h*z)^2)).trans t3
  have d : |h^2/2*dir (dir F v) v x| ≤ T := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^2/2)]
    apply (mul_le_mul_of_nonneg_left (((reg.next v).next v).bound x) (by positivity)).trans
    calc
      _ ≤ h^2*(C*z*z) := by gcongr; nlinarith [sq_nonneg h]
      _ = C*(h*z)^2 := by ring
      _ ≤ T := t3
  have c := (abs_add_le ..).trans (add_le_add ((reg.bound x).trans t1) l)
  have e := (abs_add_le ..).trans (add_le_add c b)
  have f := (abs_add_le ..).trans (add_le_add e d)
  exact (abs_sub ..).trans ((add_le_add ((reg.bound y).trans t1) f).trans_eq (by unfold T; ring))

def dataV (x : Vec p) : Vec p := fun j => (x j)^2
def gaussV (_ : Vec p) : Vec p := fun _ => 1

theorem dataV_bound (x : Vec p) : ‖vert (dataV x)‖ ≤ size x ^ 2 := by
  rw [vert,Prod.norm_def,norm_zero]
  apply max_le (sq_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro j
  change ‖(x j)^2‖ ≤ _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x j).trans (le_max_right ..)) 2

theorem gaussV_bound (x : Vec p) : ‖vert (gaussV x)‖ ≤ size x ^ 2 := by
  rw [vert,Prod.norm_def,norm_zero]
  apply max_le (sq_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro j
  change ‖(1:ℝ)‖ ≤ _
  rw [norm_one]
  exact one_le_pow₀ (le_max_left ..)

theorem hstep_pos (np : 0 < n) : 0 < stepSize n := by unfold stepSize; positivity

theorem cut_eq (np : 0 < n) (x : Vec p) (hx : stepSize n * size x ≤ 1) :
    cutVec (√(n:ℝ)) x = x := by
  have hp : 0 < √(n:ℝ) := by positivity
  have le := (inv_mul_le_iff₀ hp).mp hx
  rw [mul_one] at le
  funext j
  exact if_pos (((norm_le_pi_norm x j).trans (le_max_right 1 ‖x‖)).trans le)

theorem data_eq (np : 0 < n) (x : Vec p) (hx : stepSize n * size x ≤ 1) :
    dataStep n x = stepSize n • horiz x + (stepSize n)^2 • vert (dataV x) := by
  ext j <;> simp [dataStep,cut_eq np x hx,horiz,vert,dataV]

theorem gauss_eq {n : ℕ} (x : Vec p) (_ : stepSize n * size x ≤ 1) :
    gaussStep n x = stepSize n • horiz x + (stepSize n)^2 • vert (gaussV x) := by
  ext j <;> simp [gaussStep,horiz,vert,gaussV]

theorem one_error (np : 0 < n) (reg : Reg (k+3) C F) (u : State p)
    (w : Vec p → Vec p) (S : Vec p → State p)
    (small : ∀ x, stepSize n * size x ≤ 1 →
      S x = stepSize n • horiz x + (stepSize n)^2 • vert (w x))
    (bd : ∀ x, ‖vert (w x)‖ ≤ size x ^ 2) (x : Vec p) :
    |F (u+S x) - poly F u (stepSize n) (horiz x) (vert (w x))| ≤
      (5*C)*stepSize n^3*size x^3 := by
  have vv : ‖horiz x‖ ≤ size x := by
    rw [horiz,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact le_max_right ..
  have hp := hstep_pos np
  have zp := size_pos x
  have cn := reg.nonneg
  rcases le_total (stepSize n * size x) 1 with lt|gt
  · rw [small x lt]
    apply (joint hp.le zp.le lt reg u _ _ vv (bd x)).trans
    gcongr; norm_num
  · exact rough hp.le zp.le gt reg u (u+S x) _ _ vv (bd x)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.one_error
