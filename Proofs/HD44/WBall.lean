import HD44.RLevelFaceVolume
import HD44.LaplaceReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open Mill Correction
open Uniform.Cubic (len extendI signs_pay)
open TrialPoly (innerBall)
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {T κ R G : ℝ} {I : Finset (Fin p)}

/-- A uniform exponential reserve for the volume of the inner ball and
all sign choices. It does not depend on the number of active labels. -/
def ballLoss (R T κ : ℝ) := |massCost T κ| + 14 + 2*|R|

theorem ballLoss_nn (R T κ : ℝ) : 0 ≤ ballLoss R T κ := by
  unfold ballLoss
  positivity

theorem ballLoss_zero (R T κ : ℝ) : ballLoss 0 T κ ≤ ballLoss R T κ := by
  simp [ballLoss]

/-- The side of a cube enclosing the selected ball. The estimate uses
only that the number of selected labels is at most the ambient dimension. -/
theorem inner_cube_side (n : ℕ) [NeZero n] (I : Finset (Fin p)) (R : ℝ) :
    2*(|R| *√(I.card:ℝ)*√(Dsize n p)) ≤ exp ((2*|R|+1)*Dsize n p) := by
  have dp := size_lb (n:=n) (p:=p)
  have dn := zero_le_one.trans dp
  have ci : (I.card:ℝ) ≤ exp (Dsize n p) := by
    have s : (I.card:ℝ) ≤ p := by
      exact_mod_cast (card_le_univ I).trans (Fintype.card_fin p).le
    have np : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    exact s.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) np).trans expD)
  have di : Dsize n p ≤ exp (Dsize n p) := by linarith [add_one_le_exp (Dsize n p)]
  have rad : √(I.card:ℝ)*√(Dsize n p) ≤ exp (Dsize n p) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt dn,sq]
    exact mul_le_mul ci di dn (exp_pos _).le
  have base : 2*|R| ≤ exp (2*|R| *Dsize n p) :=
    (le_mul_of_one_le_right (by positivity) dp).trans
      (by linarith only [add_one_le_exp (2*|R| *Dsize n p)])
  rw [add_mul,one_mul,exp_add]
  refine le_trans ?_ (mul_le_mul base rad (by positivity) (exp_pos _).le)
  exact le_of_eq (by ring)

/-- A finite Lebesgue volume bound, valid even for the empty block. -/
theorem innerBall_volume (n : ℕ) [NeZero n] (I : Finset (Fin p)) (R : ℝ) :
    volume (innerBall n I R) < ⊤ ∧
    volume.real (innerBall n I R) ≤ exp ((2*|R|+1)*((I.card:ℝ)*Dsize n p)) := by
  let r := |R| *√(I.card:ℝ)*√(Dsize n p)
  let z : I → ℝ := fun _ => r
  have rn : 0 ≤ r := by unfold r;positivity
  have sub : innerBall n I R ⊆ Set.Icc (-z) z := by
    intro v hv
    have h (i : I) : |v i| ≤ r := by
      have rad : len I v ≤ r := le_trans hv
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self R) (sqrt_nonneg _)) (sqrt_nonneg _))
      refine le_trans ?_ rad
      apply Real.le_sqrt_of_sq_le
      have l := single_le_sum (f:=fun j => extendI I v j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i.val)
      simpa [sq_abs,extendI,i.property] using l
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  have fin : volume (Set.Icc (-z) z) < ⊤ := isCompact_Icc.measure_lt_top
  refine ⟨lt_of_le_of_lt (measure_mono sub) fin,(measureReal_mono sub fin.ne).trans ?_⟩
  rw [Measure.real,Real.volume_Icc_pi_toReal (show -z ≤ z from fun i => neg_le_self rn)]
  simp only [z,Pi.neg_apply,sub_neg_eq_add,prod_const,card_univ,Fintype.card_coe]
  rw [show (2*|R|+1)*((I.card:ℝ)*Dsize n p) = I.card*((2*|R|+1)*Dsize n p) by ring,
      exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((show r+r = 2*r by ring).trans_le (inner_cube_side n I R)) _

theorem signs_loss_core (ne : I.Nonempty) (hg : massCost T κ+13 ≤ G) :
    (∑ _u : I → Bool,exp (-G*((I.card:ℝ)*Dsize n p))) ≤
      exp (-blockExponent n p I.card T κ)/8 := by
  let x := (I.card:ℝ)*Dsize n p
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have xp : 1 ≤ x := one_le_mul_of_one_le_of_one_le kp size_lb
  have ex : 8 ≤ exp (7*x) := by linarith only [xp,add_one_le_exp (7*x)]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have pay := signs_pay I n (G-1)
  rw [sub_add_cancel] at pay
  refine pay.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left ex (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp,blockExponent]
  change -(G-1)*x+7*x ≤ -((massCost T κ+5)*x)
  linarith only [mul_le_mul_of_nonneg_right hg (zero_le_one.trans xp)]

theorem signs_loss (ne : I.Nonempty) (hg : ballLoss 0 T κ ≤ G) :
    (∑ _u : I → Bool,exp (-G*((I.card:ℝ)*Dsize n p))) ≤
      exp (-blockExponent n p I.card T κ)/8 := by
  apply signs_loss_core ne
  simp only [ballLoss,abs_zero] at hg
  linarith only [hg,le_abs_self (massCost T κ)]

/-- Integrating a spatially uniform error and then summing over all
signs consumes at most one eighth of the block allowance. -/
theorem ball_loss (ne : I.Nonempty) (hg : ballLoss R T κ ≤ G) (t : Vec p) :
    (∑ _u : I → Bool, ∫ _x in Uniform.Cubic.orthant I t ∩ innerBall n I R,
      exp (-G*((I.card:ℝ)*Dsize n p))) ≤ exp (-blockExponent n p I.card T κ)/8 := by
  have hh : massCost T κ+13 ≤ G-(2*|R|+1) := by
    unfold ballLoss at hg
    linarith only [hg,le_abs_self (massCost T κ)]
  refine le_trans ?_ (signs_loss_core ne hh)
  apply sum_le_sum
  intro u _
  rw [setIntegral_const,smul_eq_mul]
  obtain ⟨fin,vol⟩ := innerBall_volume n I R
  have v := (measureReal_mono (μ:=volume)
    (Set.inter_subset_right (s:=Uniform.Cubic.orthant I t)) fin.ne).trans vol
  refine (mul_le_mul_of_nonneg_right v (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

end HD44.Six.Counts.SparseRank.Tiles
