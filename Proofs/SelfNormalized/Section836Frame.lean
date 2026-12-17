import SelfNormalized.Section836Extract
import SelfNormalized.Section835Covariance
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)}
variable {x y : Rows n p}

theorem frame_eq [NeZero n] (J : Fin k → Fin p) (y : Rows n p) (v : Fin k → ℝ) :
    (∑ i, (project (centeredDesign J y) v i)^2) =
      bil (fun j l => crossTotal (centered y) (J j) (J l)/n) v v := by
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  let d := centeredDesign J y
  have id (j l : Fin k) :
      crossTotal (centered y) (J j) (J l)/n = ∑ i,d i j*d i l := by
    change (∑ i, (centered y i (J j)*centered y i (J l)))/n =
      ∑ i,(centered y i (J j)/√(n:ℝ))*(centered y i (J l)/√(n:ℝ))
    simp_rw [div_mul_div_comm,Real.mul_self_sqrt np.le,←sum_div]
  unfold bil
  simp_rw [id]
  have g := WildCountSupport.EmpiricalGram.gram_sample_form
    (fun j (i : Fin n) => d i j) (fun i : Fin n => i) v
  unfold WildCountSupport.EmpiricalGram.form WildCountSupport.EmpiricalGram.empiricalGram at g
  change (∑ i,(∑ j,d i j*v j)^2) = _
  simp_rw [mul_comm (d _ _) (v _), ←g]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem frame_error (R S : Fin k → Fin k → ℝ) (v : Fin k → ℝ) (kp : 0 < κ)
    (ok : ∀ j l, (1+k:ℝ)*|R j l-S j l| ≤ κ/2) :
    |bil R v v - bil S v v| ≤ κ/2*OrdinaryWildThreeHalves.energy v := by
  have kp' : (0:ℝ)<1+k := by positivity
  have a (j l : Fin k) : |v j*(R j l*v l)-v j*(S j l*v l)| ≤
      κ/2/(1+k)*((v j^2+v l^2)/2) := by
    rw [show v j*(R j l*v l)-v j*(S j l*v l) = (R j l-S j l)*(v j*v l) by ring,abs_mul]
    apply mul_le_mul ((le_div_iff₀' kp').mpr (ok j l)) _ (abs_nonneg _) (by positivity)
    rw [abs_mul]
    nlinarith only [sq_nonneg (|v j|-|v l|),sq_abs (v j),sq_abs (v l)]
  unfold bil
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have b (j : Fin k) : |(∑ l,v j*(R j l*v l))-(∑ l,v j*(S j l*v l))| ≤
      ∑ l,κ/2/(1+k)*((v j^2+v l^2)/2) := by
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun l _ => a j l))
  refine (sum_le_sum (fun j _ => b j)).trans ?_
  simp only [←mul_sum,←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold OrdinaryWildThreeHalves.energy
  have en : 0 ≤ ∑ j,v j^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ kp']
  linarith only [mul_nonneg kp.le en]

theorem frame_lower [NeZero n] (law : dataClass P M κ K)
    (J : Fin k ↪ Fin p) (y : Rows n p) (kp : 0 < κ)
    (ok : ∀ j l, (1+k:ℝ)*|crossTotal (centered y) (J j) (J l)/n-correl P (J j) (J l)| ≤ κ/2)
    (v : Fin k → ℝ) :
    κ/8 * OrdinaryWildThreeHalves.energy v ≤ ∑ i,(project (centeredDesign J y) v i)^2 := by
  rw [frame_eq]
  have a := (population_block_spectrum P law J v).1
  have h := frame_error (fun j l => crossTotal (centered y) (J j) (J l)/n)
    (blockPopulation P J) v kp ok
  have en : 0 ≤ OrdinaryWildThreeHalves.energy v := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [(abs_le.mp h).1,a,mul_nonneg kp.le en]
#print axioms frame_lower
end OrdinaryWildThreeHalves.Calibration.Endpoints
