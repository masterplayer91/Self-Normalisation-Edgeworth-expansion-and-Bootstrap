import SelfNormalized.Section834Column
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable {P : ProbabilityMeasure (Vec p)} {g : Vec p → ℝ} {r R C : ℝ}
variable {ω : Fin p → ℝ}

def bill (R K r : ℝ) (ω : Fin p → ℝ) (x : Fin m → Vec p) :=
  R + ∑ j, ω j * column K r (fun v => v j) x

theorem split {k l : ℕ} (x : Fin k → Vec p) (y : Fin l → Vec p)
    (kn : 0 ≤ K) (rn : 0 ≤ r) (rp : 0 ≤ R) (nn : ∀ j, 0 ≤ ω j) :
    bill R K r ω (Fin.append x y) ≤ bill R (2*K) r ω x + bill R (2*K) r ω y := by
  unfold bill
  rw [add_add_add_comm R _ R, ←sum_add_distrib]
  refine add_le_add (le_add_of_nonneg_right rp) (sum_le_sum fun j _ => ?_)
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (col_split x y kn rn (fun v => v j)) (nn j)

theorem price [NeZero m] (kn : 0 ≤ K) (rn : 0 ≤ r) (mn : 0 ≤ M)
    (bs : m*r ≤ R) (rs : R ≤ 1) (mom : Moments (P:Measure (Vec p)) M)
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (nn : ∀ j, 0 ≤ ω j) (ws : ∑ j, ω j ≤ C) :
    let Q := rowTilt P g gm cap
    Integrable (bill (m:=m) R K r ω) (sample Q m) ∧
    (∫ x, bill R K r ω x ∂sample Q m) ≤ (1+C*colConst K A M)*R := by
  intro Q
  have z := fun j : Fin p => col_tilt kn rn mn bs rs
    (measurable_pi_apply j) (mom.int4 j) (mom.mom4 j) gm cap
  have i := fun (j : Fin p) (_ : j ∈ univ) => (z j).1.const_mul (ω j)
  refine ⟨(integrable_const _).add (integrable_finset_sum univ i),?_⟩
  unfold bill
  rw [integral_add (integrable_const _) (integrable_finset_sum univ i),
    integral_const,measureReal_univ_eq_one,one_smul,integral_finset_sum univ i,add_mul,one_mul,mul_assoc]
  refine add_le_add le_rfl ?_
  have rp := (show 0 ≤ (m:ℝ)*r by positivity).trans bs
  have cp : 0 ≤ colConst K A M := by unfold colConst capConst tiltConst; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ws (mul_nonneg cp rp))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (z j).2 (nn j)

theorem cubic [NeZero n] [NeZero m] (size : m ≤ n)
    (kn : 0 ≤ K) (dn : 0 ≤ D) (mn : 0 ≤ M) (rs : D^3/(n:ℝ) ≤ 1)
    (mom : Moments (P:Measure (Vec p)) M)
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (nn : ∀ j, 0 ≤ ω j) (ws : ∑ j, ω j ≤ C) :
    let Q := rowTilt P g gm cap
    let b := bill (m:=m) (D^3/(n:ℝ)) (2*K) (D^3/(n:ℝ)^2) ω
    Integrable b (sample Q m) ∧
    (∫ x, b x ∂sample Q m) ≤ (1+C*colConst (2*K) A M)*(D^3/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have a : (m:ℝ)*(D^3/(n:ℝ)^2) ≤ D^3/n := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
      (show 0 ≤ D^3/(n:ℝ)^2 by positivity)).trans_eq ?_
    field_simp
    ring
  exact price (by positivity) (by positivity) mn a rs mom gm cap nn ws
#print axioms cubic
end OrdinaryWildThreeHalves.Calibration.Endpoints
