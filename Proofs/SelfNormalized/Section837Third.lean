import SelfNormalized.Section837Risk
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
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {v : Fin n → ℝ} {s β : ℝ}

def cubicError (l : ℝ) (x : Rows n p) (v : Fin n → ℝ) :=
  ∑ i,(markCube w l (draw x v) i-v i^3*markCube w l x i)

theorem cube_draw (x : Rows n p) (v : Fin n → ℝ) (i : Fin n) :
    w.forms.cube (draw x v i) = v i^3*w.forms.cube (centered x i) := by
  simp only [Forms.cube,Weights.forms,applySum,draw,weighted,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem cubic_translation [NeZero n] (x : Rows n p) (v : Fin n → ℝ) (lo : 0 ≤ l) :
    let y := draw x v
    |cubicError w l x v| ≤ l*squareTensor w y +
      32*(l^2/(n:ℝ)^2)*(∑ i,w.forms.envelope (y i)) := by
  intro y
  let d := √(l/(n:ℝ))
  let t := vectorMean y
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have e (i) : markCube w l y i - v i^3*markCube w l x i =
      (l/n)*(d*((w.forms.translate t).cube (y i)-w.forms.cube (y i))) := by
    unfold markCube d t
    rw [shifted_cube]
    rw [show w.forms.cube (y i) = _ from cube_draw w x v i]
    ring
  unfold cubicError
  apply (abs_sum_le_sum_abs ..).trans
  have c (i : Fin n) :
      |markCube w l y i-v i^3*markCube w l x i| ≤
      (l/n)*(squareTensor w y + 16*d^2*(w.forms.envelope (y i)+w.forms.envelope t)) := by
    rw [e i,abs_mul,abs_of_nonneg (show 0 ≤ l/(n:ℝ) by positivity)]
    exact mul_le_mul_of_nonneg_left ((w.forms.centered_cube t (y i) d).trans
       (add_le_add (center_mass w y) le_rfl)) (by positivity)
  refine (sum_le_sum (s:=univ) fun i _ => c i).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (env_mean w y)) (by positivity))) (by positivity)).trans ?_
  unfold d
  rw [sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp;ring)
#print axioms cubic_translation
end OrdinaryWildThreeHalves.Calibration.Endpoints
