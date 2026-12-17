import SelfNormalized.Section827PopMixResult
import SelfNormalized.Section827SymmetryPolynomial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable {k:ℕ} {H:ℝ} {f:RankPlane p→ℂ}
def shiftScatter (d:ScatterSpace p) (f:RankPlane p→ℂ) (z:RankPlane p):ℂ:=f (z.1,z.2+d)

theorem shift_smooth (hf:SmoothBand m k n H f) (d:ScatterSpace p):
    SmoothBand m k n H (shiftScatter d f):=by
  refine ⟨hf.1.comp (show Measurable (fun z:RankPlane p=>(z.1,z.2+d)) by fun_prop),?_⟩
  intro s hs
  obtain ⟨c,i,l,h⟩:=hf.2 s hs
  let g:=fun t:ScatterSpace p=>f (s,t)
  change ContDiff ℝ _ (fun t=>g (t+d)) ∧ _
  refine ⟨c.comp (contDiff_id.add contDiff_const),?_,?_,?_⟩
  · intro j hj
    change Integrable (iteratedFDeriv ℝ j (fun t=>g (t+d))) volume
    rw [iteratedFDeriv_comp_add_right']
    exact ((measurePreserving_add_right volume d).integrable_comp (i j hj).aestronglyMeasurable).mpr (i j hj)
  · exact (integral_add_right_eq_self (fun x=>‖g x‖) d).le.trans l
  change (∫t,‖iteratedFDeriv ℝ (scatterOrder p) (fun x=>g (x+d)) t‖)≤_
  rw [iteratedFDeriv_comp_add_right']
  exact (integral_add_right_eq_self (fun x=>‖iteratedFDeriv ℝ (scatterOrder p) g x‖) d).le.trans h

theorem shift_transform (d:ScatterSpace p) (g:ScatterSpace p→ℂ) (t:ScatterSpace p):
    scatterTransform (fun x=>g (x+d)) t=
      scatterTransform g t*Complex.exp (↑(∑i,t i*d i)*Complex.I):=by
  unfold scatterTransform
  rw [←integral_mul_const]
  conv_rhs => rw [←integral_add_right_eq_self _ d]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [show (∑i,t i*d i)=(∑i,d i*t i) by simp only [mul_comm]]
  rw [mul_right_comm,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  ring_nf

theorem shift_weight (d:ScatterSpace p) (z:RankPlane p):
    scatterWeight m n (shiftScatter d f) z=
      scatterWeight m n f z*Complex.exp (↑(∑i,z.2 i*d i)*Complex.I):=by
  by_cases h:‖z.1‖≤(n:ℝ)^m
  · simp only [scatterWeight,if_pos h,shiftScatter]
    rw [shift_transform d (fun x=>f (z.1,x)),mul_assoc]
  simp [scatterWeight,h]

#print axioms shift_smooth
#print axioms shift_weight
end SelfNormalized.TwoRunBounds.Pop
end
