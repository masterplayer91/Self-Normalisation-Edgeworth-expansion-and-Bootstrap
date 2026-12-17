import SelfNormalized.Section827PopOmit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]

def approx (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=partialSum n (actual P n z) (base P n z)
def error (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=actual P n z^n-approx P n z
def bill (P:RowLaw p) (a:ℝ):ℝ:=4*(price P)^4*exp (4*a)
theorem bill_nn (P:RowLaw p) (a:ℝ):0≤bill P a:=by unfold bill;positivity

theorem fourth_price [NeZero n] (std:standardRows P) (hm:momentBound P 3 M)
    (z:RankPlane p):
    (n.choose 4:ℝ)*‖actual P n z-base P n z‖^4≤
      (price P)^4 / (n:ℝ)^2 *freqAmp z^12:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h:(n.choose 4:ℝ)≤(n:ℝ)^4:=by exact_mod_cast Nat.choose_le_pow n 4
  refine (mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (local_price std hm n z) 4)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,←pow_mul,div_pow,show (3*4:ℕ)=12 by decide,show (√(n:ℝ))^12=(n:ℝ)^6 from by
    rw [show (12:ℕ)=2*6 by decide,pow_mul,sq_sqrt np.le]]
  field_simp;ring

theorem cf_error [NeZero n] (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (ap:0<a) (ad:a≤damping b ρ) (z:RankPlane p):
    ‖error P n z‖ ≤ bill P a/(n:ℝ)^2 *freqAmp z^12 *exp (-a*min (n:ℝ) (firstEnergy z)):=by
  have en:0≤firstEnergy z:=by unfold firstEnergy;positivity
  have ee:exp (-damping b ρ*min 1 (firstEnergy z/n)) ≤ exp (-a*min 1 (firstEnergy z/n)):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ad)
      (le_min zero_le_one (div_nonneg en (Nat.cast_nonneg n))))
  have hf:=(actual_damping gap bp ru n z).trans ee
  have hg:=(base_damping gap bp ru hm n z).trans ee
  have cost:=fourth_price (n:=n) std hm z
  have k:=fun (t:ℝ) (ht:t∈Icc (0:ℝ) 1)=>mul_le_mul cost
    (omit_decay (n:=n) (k:=4) le_rfl en ap hf hg ht) (norm_nonneg _) (by positivity)
  refine (remainder_bound (M:=(price P)^4/(n:ℝ)^2*freqAmp z^12*(exp (4*a)*exp (-a*min (n:ℝ) (firstEnergy z)))) n (actual P n z) (base P n z) (fun t ht=>?_)).trans_eq ?_
  · rw [step,norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
    exact k t ht
  unfold bill;ring

#print axioms cf_error
end SelfNormalized.TwoRunBounds.Pop
end
