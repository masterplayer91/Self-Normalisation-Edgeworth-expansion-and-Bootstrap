import HD44.Scatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
abbrev Two := Fin 2 → ℝ
abbrev N := gaussianReal 0 1
variable {x : Rows n p} {j k' : Fin p}

open Complex in
theorem two_ext {μ ν : Measure Two} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u v : ℝ, (∫ z, cexp ((u*z 0 + v*z 1 : ℝ)*I) ∂μ) =
      ∫ z, cexp ((u*z 0 + v*z 1 : ℝ)*I) ∂ν) : μ = ν := by
  let L : Two →ₗ[ℝ] Two →ₗ[ℝ] ℝ :=
    { toFun := fun z =>
        { toFun := fun t => t 0 * z 0 + t 1 * z 1
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    (L:=L) ?_ ?_ (fun w => h (w 0) (w 1))
  · intro u hu he
    have a := LinearMap.congr_fun he ![1,0]
    have b := LinearMap.congr_fun he ![0,1]
    simp [L] at a b
    apply hu
    ext i
    fin_cases i <;> simp [a,b]
  · change Continuous (fun t : Two × Two => t.2 0 * t.1 0 + t.2 1 * t.1 1)
    fun_prop

def prj (x : Rows n p) (j : Fin p) (i : Fin n) := x i j / columnNorm x j
def rij (x : Rows n p) (j k : Fin p) := ∑ i,prj x j i * prj x k i
def coords (x : Rows n p) (j k : Fin p) (z : Fin n → ℝ) : Two :=
  ![linCol x j z,linCol x k z]
def makePair (r : ℝ) (u : Two) : Two :=
  ![u 0,r*u 0 + √(1-r^2)*u 1]

theorem coords_meas (x : Rows n p) (j k : Fin p) : Measurable (coords x j k) := by
  apply measurable_pi_lambda
  intro i; fin_cases i <;> simp [coords,linCol] <;> fun_prop

theorem make_meas (r : ℝ) : Measurable (makePair r) := by
  apply measurable_pi_lambda
  intro i;fin_cases i <;> simp [makePair] <;> fun_prop

theorem unit (hx : safe x) (j : Fin p) : ∑ i, prj x j i ^2 = 1 := by
  simp only [prj,div_pow,←sum_div]
  apply (div_eq_one_iff_eq (pow_ne_zero 2 (hx j))).mpr
  unfold columnNorm;rw [Real.sq_sqrt (by positivity)]

theorem lin_eq (x : Rows n p) (j : Fin p) (z : Fin n → ℝ) :
    linCol x j z = ∑ i, prj x j i * z i := by
  unfold linCol prj
  rw [sum_div]; exact sum_congr rfl fun i _ => by ring

theorem var_eq (hx : safe x) (j k : Fin p) (u v : ℝ) :
    ∑ i, (u*prj x j i + v*prj x k i)^2 = u^2+v^2+2*u*v*rij x j k := by
  have a (i) : (u*prj x j i + v*prj x k i)^2 =
      u^2*prj x j i^2 + v^2*prj x k i^2 + 2*u*v*(prj x j i * prj x k i) := by ring
  simp only [a,sum_add_distrib,←mul_sum,unit hx,rij,mul_one]

end GaussianPair
end HD44.Six
