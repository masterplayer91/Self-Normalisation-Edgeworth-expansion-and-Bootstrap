import SelfNormalized.Section837Array
import SelfNormalized.Section837Inverse
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}

def fourth (ν : ProbabilityMeasure ℝ) := ∫ v : ℝ,v^4 ∂(ν:Measure ℝ)

theorem fourth_cap (wt : boundedWeights ν B) : |fourth ν| ≤ B^4 := by
  have pt : ∀ᵐ v ∂(ν:Measure ℝ), v^4 ≤ B^4 := by
    filter_upwards [wt.2.2] with v h
    refine le_trans ?_ (pow_le_pow_left₀ (abs_nonneg _) h 4)
    rw [← abs_pow,abs_of_nonneg (by positivity)]
  have iv : Integrable (fun v : ℝ => v^4) (ν:Measure ℝ) := by
    refine (integrable_const (B^4)).mono' (by fun_prop) ?_
    filter_upwards [pt] with v h
    rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤v^4)]
  unfold fourth
  rw [abs_of_nonneg (integral_nonneg (fun _ => by positivity))]
  simpa using integral_mono_ae iv (integrable_const (B^4)) pt

theorem coeff_mark (sc : PolyScale R n p k)
    (dd : 1 ≤ D) (bn : 0 ≤ B) (bn' : markCharge B A ≤ R)
    (ub : D^2*(∑ i,markRadius w B l α x i^2) ≤ markCharge B A*b)
    (small : 16*b ≤ 1) (bp : 0 ≤ b) (i : Fin n) :
    Mag R 3 (α*markQuad w l x i) ∧ Mag R 3 (α*markCube w l x i) := by
  have m : markRadius w B l α x i ^2 ≤ R^2 := by
    have z : (markRadius w B l α x i)^2 ≤ ∑ a,markRadius w B l α x a^2 :=
      single_le_sum (s:=univ) (f:=fun a => markRadius w B l α x a^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    refine z.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ dd)).trans
      (ub.trans ?_))
    exact (mul_le_mul_of_nonneg_right bn' bp).trans
      ((mul_le_of_le_one_right sc.pos.le (by linarith only [small])).trans (le_self_pow₀ sc.one (by decide)))
  have e := le_of_sq_le_sq m sc.pos.le
  unfold markRadius at e
  have q := mul_nonneg (abs_nonneg (α*markQuad w l x i)) (sq_nonneg B)
  have c := mul_nonneg (abs_nonneg (α*markCube w l x i)) (show 0 ≤ B^3 by positivity)
  constructor
  · exact (Mag.first (by linarith only [e,q,c,abs_nonneg (α*markCube w l x i)] :
      |α*markQuad w l x i| ≤ R)).raise sc.one (by decide)
  exact (Mag.first (by linarith only [e,q,c,abs_nonneg (α*markQuad w l x i)] :
      |α*markCube w l x i| ≤ R)).raise sc.one (by decide)

def moveCoeff (ν : ProbabilityMeasure ℝ) (l α : ℝ) (x y : Rows n p) (u : Fin k → Fin p)
    (i : Fin n) (j : Fin k) :=
  centeredDesign u y i j*α*(markQuad w l x i + markCube w l x i*fourth ν)

theorem coeff_bound (sc : PolyScale R n p k) (wt : boundedWeights ν B)
    (br : B^4 ≤ R) (vm : ∀ i j,Mag R 3 (centeredDesign u y i j))
    (cost : ∀ i,Mag R 3 (α*markQuad w l x i) ∧ Mag R 3 (α*markCube w l x i))
    (i : Fin n) (j : Fin k) :
    Mag R 8 (moveCoeff w ν l α x y u i j) := by
  have c := (cost i).2.times (Mag.first ((fourth_cap wt).trans br))
  have a := ((cost i).1.raise sc.one (by decide : 3 ≤ 4)).plus c sc.lb
  unfold moveCoeff
  rw [mul_assoc,mul_add,←mul_assoc α (markCube w l x i)]
  exact (vm i j).times a

#print axioms coeff_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
