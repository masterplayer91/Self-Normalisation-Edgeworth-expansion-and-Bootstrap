import SelfNormalized.Section828Symbols
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


theorem raw_prod (u:RankPlane p) (x:Rows n p) :
    rawOsc u x = ∏i,rowWave n u (x i) := by
  rw [rawOsc,plane_pair,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

theorem reference_prod (u:RankPlane p) (x:Rows n p) :
    gaussOsc u x = ∏i,mixArm (lin n u (x i)) (quad n u (x i)) := by
  simp only [mixArm,Finset.prod_mul_distrib]
  rw [mul_comm]
  rfl

theorem markJet_prod (z:RankPlane p) (x:Rows n p) :
    markJet z x =
      momentSum 1 (doubleMark n z 1) (fun y=>mixArm (lin n z y) (quad n z y)) x +
      momentSum 2 (doubleMark n z 2) (fun y=>mixArm (lin n z y) (quad n z y)) x := by
  have e:=exact_arms z x
  dsimp only at e
  have eq:momentSum 0 (fun _=>1) (fun y=>mixArm (lin n z y) (quad n z y)) x=gaussOsc z x:=by
    simp [momentSum,reference_prod]
  rw [eq,gaussOsc,evenPolynomial,mul_add,mul_add,add_assoc,add_assoc] at e
  rw [markJet,mul_add]
  exact add_left_cancel e

def marked (n:ℕ) (z:RankPlane p) (f:(Fin p→ℝ)→ℂ) (x:Rows n p) : ℂ :=
  momentSum 1 (doubleMark n z 1) f x + momentSum 2 (doubleMark n z 2) f x

theorem moment_mul (x:Rows n p) (h f g:(Fin p→ℝ)→ℂ) (k:ℕ):
    momentSum k h f x * (∏i,g (x i)) = momentSum k h (fun y=>f y*g y) x:=by
  simp only [momentSum,Finset.sum_mul,Finset.prod_mul_distrib,mul_assoc]

theorem joint_product (z u:RankPlane p) (x:Rows n p):
    markJet z x * evenDiff u x =
      (marked n z (doubleArm n z u) x + marked n z (doubleArm n z (flipNum u)) x -
        2 * marked n z (doubleRef n z u) x)/2:=by
  rw [evenDiff,raw_prod,raw_prod,reference_prod,markJet_prod]
  rw [mul_sub,←mul_div_assoc,mul_add]
  have mx (f:(Fin p→ℝ)→ℂ) :
      (momentSum 1 (doubleMark n z 1) (fun y=>mixArm (lin n z y) (quad n z y)) x +
       momentSum 2 (doubleMark n z 2) (fun y=>mixArm (lin n z y) (quad n z y)) x) * (∏i,f (x i)) =
      marked n z (fun y=>mixArm (lin n z y) (quad n z y)*f y) x:=by
    rw [add_mul,moment_mul,moment_mul]
    rfl
  rw [mx,mx,mx (fun y=>mixArm (lin n u y) (quad n u y))]
  change (_ + _)/2 - marked n z (doubleRef n z u) x = _
  rw [sub_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

def layerMean (P:RowLaw p) (n:ℕ) (z:RankPlane p) (k:ℕ) (f:(Fin p→ℝ)→ℂ) : ℂ :=
  let μ:Measure (Fin p→ℝ):=P
  (n.choose k:ℂ) * ((∫y,doubleMark n z k y * f y ∂μ)^k*(∫y,f y ∂μ)^(n-k))

theorem marked_int (P:RowLaw p) (n:ℕ) (z:RankPlane p) (f:(Fin p→ℝ)→ℂ)
    (hi:Integrable f (P:Measure (Fin p→ℝ)))
    (ht:∀k,Integrable (fun y=>doubleMark n z k y * f y) (P:Measure (Fin p→ℝ))):
    Integrable (marked n z f) (sample P n) ∧
    (∫x,marked n z f x ∂sample P n)=layerMean P n z 1 f+layerMean P n z 2 f:=by
  have m₁:=moment_sum_integral P hi (ht 1) n 1
  have m₂:=moment_sum_integral P hi (ht 2) n 2
  refine ⟨m₁.1.add m₂.1,?_⟩
  unfold marked
  rw [integral_add m₁.1 m₂.1,m₁.2,m₂.2]
  rfl

def layerResidue (P:RowLaw p) (n:ℕ) (z u:RankPlane p) (k:ℕ) : ℂ :=
  layerMean P n z k (doubleArm n z u) + layerMean P n z k (doubleArm n z (flipNum u)) -
    2 * layerMean P n z k (doubleRef n z u)

end SelfNormalized.TwoRunBounds.Pop
end
