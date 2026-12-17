import HD44.RMassCut
import HD44.RLiftDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {q η T α b : ℝ}
variable [NeZero n] [NeZero m] [NeZero p]

def shiftFactor (η T : ℝ) := cutFactor η T + bulkFactor T + 1

def massFactor (η T b : ℝ) := b*shiftFactor η T^2 + 4

theorem massFactor_nn (bn : 0 ≤ b) : 0 ≤ massFactor η T b :=
  add_nonneg (mul_nonneg bn (sq_nonneg _)) (by norm_num)

def stepVector (D : Rows m p) (J : Finset (Fin p)) (q η T : ℝ) : Vec p :=
  fun j => side J j * (shiftFactor η T * q) * columnNorm D j

theorem step_cost (sy : safe D) (L : Controlled D I b) (J : Finset (Fin p)) :
    dot (L.map (stepVector D J q η T)) (L.map (stepVector D J q η T)) ≤
      b * (I.card:ℝ) * (shiftFactor η T * q)^2 := by
  have a (j : Fin p) : (stepVector D J q η T j / columnNorm D j)^2 =
      (shiftFactor η T*q)^2 := by
    rw [stepVector, mul_div_cancel_right₀ _ (sy j)]
    unfold side
    split <;> simp
  refine (L.bound _).trans_eq ?_
  simp_rw [a,sum_const,nsmul_eq_mul,mul_assoc]

theorem step_entry (ctrl : Central n D q η T α) (loc : Location n p q T)
    (L : Controlled D I b) (J : Finset (Fin p)) :
    {z | ∀ j, |linCol D j z| ≤ bulkFactor T*q} ⊆
      {z | L.map (stepVector D J q η T)+z ∈
        baseSet D I J (fun j => cut n D q α * columnNorm D j)} := by
  intro z hz j hj
  have cn : 0 < columnNorm D j :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (ctrl.gate.safeX j).symm
  have e : col D j (L.map (stepVector D J q η T)+z) =
      stepVector D J q η T j + col D j z := by
    rw [←L.right (stepVector D J q η T) j hj]
    simp only [col, Pi.add_apply,add_mul,sum_add_distrib]
  have g : |col D j z| ≤ bulkFactor T*q*columnNorm D j := by
    have w := hz j
    rw [linCol,abs_div,abs_of_pos cn,div_le_iff₀ cn] at w
    exact w
  have u := mul_le_mul_of_nonneg_right (cut_multiple ctrl loc) cn.le
  have qp := mul_pos loc.sp cn
  change cut n D q α * columnNorm D j < side J j * col D j _
  rw [e,stepVector,shiftFactor]
  unfold side
  split <;> linarith only [u,qp,(abs_le.mp g).1,(abs_le.mp g).2]

theorem step_exponent (bn : 0 ≤ b) (ne : I.Nonempty) :
    exp (-(massFactor η T b * I.card) * (1+q^2)) ≤
      exp (-(b * (I.card:ℝ) * (shiftFactor η T * q)^2))/4 := by
  have hp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have x : 0 ≤ b*shiftFactor η T^2*I.card := by positivity
  have y : 0 ≤ (I.card:ℝ)*q^2 := by positivity
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine le_trans (mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ exp 4 by
    linarith only [add_one_le_exp 4]) (exp_pos _).le) ?_
  rw [←exp_add,exp_le_exp,massFactor]
  linarith only [x,y,hp]

end HD44.Six.Counts.SparseRank.Tilt.Jet
