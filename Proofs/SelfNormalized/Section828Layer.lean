import SelfNormalized.Section828Factor
import SelfNormalized.Section828MomentInt
import SelfNormalized.Section828Pair
import SelfNormalized.Section828DecayResult
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n]

theorem joint_layers (hm:momentBound P 6 M) (n:ℕ) (z u:RankPlane p):
    jointCF P n z u=(layerResidue P n z u 1 + layerResidue P n z u 2)/2:=by
  have f(v:RankPlane p):=marked_int P n z (doubleArm n z v)
    (double_int P n z v).1 (fun k=>(double_mark_int hm n z v k).1)
  have g:=marked_int P n z (doubleRef n z u) (double_int P n z u).2
    (fun k=>(double_mark_int hm n z u k).2)
  simp only [jointCF,joint_product]
  have h:Integrable (fun x=>marked n z (doubleArm n z u) x + marked n z (doubleArm n z (flipNum u)) x) (sample P n) := (f u).1.add (f (flipNum u)).1
  rw [integral_div,integral_sub h (g.1.const_mul (2:ℂ)),
    integral_add (f u).1 (f (flipNum u)).1,integral_const_mul,(f u).2,(f (flipNum u)).2,g.2]
  unfold layerResidue
  ring

theorem flip_ref (n:ℕ) (z u:RankPlane p):
    doubleRef n z (flipNum u)=doubleRef n z u:=by
  funext y
  have e:lin n (flipNum u) y= -lin n u y:=by
    simp [lin,flipNum,Finset.sum_neg_distrib,neg_div]
  have q:quad n (flipNum u) y=quad n u y:=rfl
  simp only [doubleRef,e,q,mixArm,rowNormal,neg_sq]

def pairEnergy (n:ℕ) (z u:RankPlane p):ℝ:=
  min (n:ℝ) (firstEnergy z)+min (n:ℝ) (firstEnergy u)

theorem flip_size (u:RankPlane p):
    freqAmp (flipNum u)=freqAmp u ∧ firstEnergy (flipNum u)=firstEnergy u:=by
  simp [freqAmp,firstEnergy,flipNum]

theorem pair_energy (z u:RankPlane p) (d:ℝ):
    -d*(min 1 (firstEnergy z/n)+min 1 (firstEnergy u/n)) = -d*pairEnergy n z u/n:=by
  have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  simp only [pairEnergy,mul_div_assoc,add_div,←min_div_div_right nn.le,div_self nn.ne']

def jointBill (P:RowLaw p) (d:ℝ):ℝ:=10*mixBudget P^4*exp (8*d)

theorem pair_price (hm:momentBound P 6 M) (z u:RankPlane p) (hk:k≤2) (d:ℝ):
    let B:=mixBudget P * freqAmp z^4 * freqAmp u^2
    let L:=mixBudget P * freqAmp z^2 * freqAmp u^4
    10*B^k*L^2/(n:ℝ)^2*exp (8*d)*exp (-d*pairEnergy n z u)≤
      jointBill P d/(n:ℝ)^2*(freqAmp z^12*exp (-d*min (n:ℝ) (firstEnergy z)))*
        (freqAmp u^12*exp (-d*min (n:ℝ) (firstEnergy u))):=by
  intro B L
  have bb:1≤B:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (mix_budget_one hm) (one_le_pow₀ (freqAmp_ge _))) (one_le_pow₀ (freqAmp_ge _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bb hk) (by norm_num: (0:ℝ)≤10))
      (sq_nonneg L)) (sq_nonneg (n:ℝ))) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [pairEnergy,mul_add,exp_add]
  unfold B L jointBill
  ring

end SelfNormalized.TwoRunBounds.Pop
end
