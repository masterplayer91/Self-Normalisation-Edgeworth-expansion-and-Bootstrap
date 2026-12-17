import FullSingleLimit
import ExtremeProduct
namespace SelfNormalized.PairedRectangleBound
open MeasureTheory Set ProbabilityTheory Specification Experiments TwoTermProducts SharpArbitraryMarks
open MomentSeparation CountedTailExpansion DeletedGaussianTail PositiveScalar MomentJets Real
open scoped ENNReal NNReal
noncomputable section
private theorem unordered {p:ℕ} (hp:4≤p) {a b:ℝ} (ha:0≤a) (hb:0≤b)
    (up:(p:ℝ)*max a b≤2) (E:ℝ):
 exp (-4)*(p:ℝ)*|b-a|/2 ≤ max |(1-a)^p-E| |(1-b)^p-E| := by
 rcases le_total a b with ab|ba
 · rw [max_eq_right ab] at up
   rw [abs_of_nonneg (sub_nonneg.mpr ab)]
   exact ExtremeProduct.common_approximation p hp ha ab up E
 · rw [max_eq_left ba] at up
   rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ba),max_comm]
   exact ExtremeProduct.common_approximation p hp hb ba up E

variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
theorem bound (n p s:ℕ) (hn:1≤n) (hp:4≤p) (W V:Weights I) (a:I→ℝ) {r σ:ℝ}
 (r0:0≤r) (r1:r≤1) (hσ:0<σ) (A x:ℝ) (x1:1≤x) (small:n*r*exp 1≤1/2)
 (size:6+16*shapeConstant+200*shapeConstant*(1+x^4)+x^2≤n) (G:Fin p→Fin p→ℝ) :
 let P:=fun H=>scaledRow p H a r A σ r0 r1
 let ν:=fun H=>scaled H a 1 A 1
 let t:=fun H=>mixed n (ν H) ⟨1-r,sub_nonneg.mpr r1⟩ ⟨r,r0⟩ x
 let B:=univ.pi (fun _:Fin p=>Iic x)
 agreement (s+1) (P W) (P V) → (p:ℝ)*max (t W) (t V)≤2 →
 exp (-4)*(p:ℝ)/2*((n:ℝ)*r*(1-r)^(n-1)*|fixed n 1 (ν W) x-fixed n 1 (ν V) x|-
   2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*r*exp 1)^2) ≤
 max |rectangleMass (P W) n B-expansion (P W) G B s n|
     |rectangleMass (P V) n B-expansion (P V) G B s n| := by
 intro P ν t B agree up
 letI (H:Weights I):IsProbabilityMeasure (ν H):= row_prob H a (by norm_num) (by norm_num) A 1
 have h:=separation n hn (ν W) (ν V) ⟨1-r,sub_nonneg.mpr r1⟩ ⟨r,r0⟩ rfl x1 small size
 have coef:0≤(n:ℝ)*r*(1-r)^(n-1):=by have := sub_nonneg.mpr r1; positivity
 let d:=fixed n 1 (ν W) x-fixed n 1 (ν V) x
 let c:=(n:ℝ)*r*(1-r)^(n-1)
 let R:=2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*r*exp 1)^2
 change |(t W-t V)-c*d|≤R at h
 have tri:=abs_sub_le (c*d) (t W-t V) 0
 simp only [sub_zero,abs_mul,abs_of_nonneg (show 0≤c from coef),abs_sub_comm (c*d) (t W-t V)] at tri
 have L:c*|d|-R≤|t V-t W|:=by rw [abs_sub_comm (t V) (t W)];linarith
 let E:=Specification.expansion (P V) G B s n
 have U:=unordered hp (show 0≤t W from ENNReal.toReal_nonneg) (show 0≤t V from ENNReal.toReal_nonneg) up E
 rw [expansion_match _ _ agree G B n,ActualExtremeRectangle.cdf n p W a r0 r1 hσ A x,
      ActualExtremeRectangle.cdf n p V a r0 r1 hσ A x]
 apply le_trans (mul_le_mul_of_nonneg_left L (show 0≤exp (-4)*(p:ℝ)/2 by positivity))
 convert U using 1 <;> ring
end
end SelfNormalized.PairedRectangleBound
#print axioms SelfNormalized.PairedRectangleBound.bound
