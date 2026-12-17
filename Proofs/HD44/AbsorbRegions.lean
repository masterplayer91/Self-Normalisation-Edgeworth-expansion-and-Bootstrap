import HD44.DirectionScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

variable {G z : ℝ}
theorem log_dim : log (4*p) ≤ 2*Dsize n p := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have pp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have q : log (2:ℝ) ≤ 2-1 := log_le_sub_one_of_pos (by norm_num)
  unfold Dsize
  rw [log_mul (by norm_num) (by linarith), show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith only [q,log_nonneg pp,log_nonneg np]

theorem two_p_sq (h : Dsize n p ≤ z) : 2*(p:ℝ)^2 ≤ exp (4*z) := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have e := exp_le_exp.mpr (show log (4*p) ≤ 2*z by linarith [log_dim (p:=p) (n:=n)])
  rw [exp_log (by positivity : 0 < 4*(p:ℝ))] at e
  rw [show 4*z = 2*z+2*z by ring,exp_add]
  nlinarith [pow_le_pow_left₀ (by positivity) e 2]

def rateA (G L : ℝ) := G+16*L+2
def rateB (G L R : ℝ) := 64*L+G+R+2
def rateC (G L R : ℝ) := 64*L+2*G+2*R+8

theorem join_three {E W : ℝ} (hd : Dsize n p ≤ z) (he : E ≤ L*z) (hw : W ≤ R*z)
    (G : ℝ) :
    exp (16*E-rateA G L*z) +
    (exp (-(rateB G L R*z)+64*E) + 2*(p:ℝ)^2*exp (rateB G L R*z-rateC G L R*z))
      * exp W ≤ exp (-G*z) := by
  have one := (size_lb (n:=n) (p:=p)).trans hd
  let δ := -G*z-2*z
  have e1 : exp (16*E-rateA G L*z) ≤ exp δ := by
    apply exp_le_exp.mpr;unfold rateA δ;linarith
  have e2 : exp (-(rateB G L R*z)+64*E)*exp W ≤ exp δ := by
    rw [←exp_add];apply exp_le_exp.mpr;unfold rateB δ;linarith
  have e3 : 2*(p:ℝ)^2*exp (rateB G L R*z-rateC G L R*z)*exp W ≤ exp δ := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (two_p_sq hd) (exp_nonneg _)) (exp_nonneg _)).trans ?_
    rw [←exp_add,←exp_add];apply exp_le_exp.mpr;unfold rateB rateC δ;linarith
  rw [add_mul]
  have e4 : 3*exp δ ≤ exp (-G*z) := by
    rw [show -G*z = 2*z+δ by unfold δ;ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2*z)]) (exp_nonneg _)
  linarith only [e1,e2,e3,e4]

theorem decay_to_transform {hw : Weight ν} {l : Labels ι p} (hv : ν = W₁ ∨ ν = W₂)
    (reg : Regular P M Y) (hd : Dsize n p ≤ z)
    (he : tiltEnergy α ≤ L*z)
    (real : (∑ j,|r j|)*(51+256)^3 ≤ R*z)
    (sc : mu n p * (coreBound n p M + rateC G L R*z) ≤ 1)
    (dec : Decay ν hw α Y l r t u (51+128) (rateA G L*z)) :
    ‖fourier Y l r t u α ν‖ ≤ exp (-G*z) :=
  (fitted_transform hv reg sc (rateB G L R*z) dec).trans (join_three hd he real G)

end Cubic
end Uniform
end HD44.Six
