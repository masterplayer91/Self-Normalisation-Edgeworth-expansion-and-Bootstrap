import SelfNormalized.Section827PopEnclosure
import SelfNormalized.Section827CombIntegral
import SelfNormalized.Section827WideReady
import SelfNormalized.Section827SymmetryPrediction
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n]
def massCost (P:RowLaw p) (a:ℝ):ℝ:=exp (4*a)+bill P a

theorem mass_pos (P:RowLaw p) (a:ℝ):0<massCost P a:=
  add_pos_of_pos_of_nonneg (exp_pos _) (bill_nn ..)

theorem mass_norm (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (z:RankPlane p):
    ‖approx P n z‖ ≤ massCost P (damping b ρ) *freqAmp z^12 *
      exp (-damping b ρ*min (n:ℝ) (firstEnergy z)):=by
  have ap:=damping_pos bp ru
  have hf:=actual_damping gap bp ru n z
  have en:0≤firstEnergy z:=by unfold firstEnergy;positivity
  have h:=omit_decay (n:=n) (k:=0) (by decide) en ap hf hf (left_mem_Icc.mpr zero_le_one)
  simp only [blend,sub_self,mul_zero,add_zero,Nat.sub_zero] at h
  have l:=cf_error (n:=n) std hm gap bp ru ap le_rfl z
  have one:1≤(n:ℝ):=by exact_mod_cast NeZero.one_le
  have bn:=div_le_self (bill_nn P (damping b ρ)) (one_le_pow₀ (n:=2) one)
  rw [massCost,add_mul,add_mul]
  have eq:approx P n z=actual P n z^n-error P n z:=by simp [error]
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (freqAmp_ge z))) (exp_pos _).le))
      (l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bn (by positivity)) (exp_pos _).le))

theorem mass_integral (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    {g:RankPlane p→ℂ} (un:0≤U)
    (wt:spectralWeight volume (damping b ρ) m n U g) (y:RankPlane p):
    Integrable (fun z=>translate y g z*approx P n z) ∧
    (∫z,‖translate y g z*approx P n z‖)≤massCost P (damping b ρ)*(U*(expCost (damping b ρ) m+1)):=by
  have fm:Measurable (approx P n):=by
    have ac:=actual_meas P n
    have ba:=base_meas P n
    unfold approx partialSum step blend;fun_prop
  exact comb_integral (damping_pos bp ru) un (mass_pos ..).le (translation y wt) fm
    (mass_norm std hm gap bp ru)

#print axioms mass_integral
end SelfNormalized.TwoRunBounds.Pop
end
