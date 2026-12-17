import SelfNormalized.Section827SymmetryAdjustment
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open Finset

theorem outer_singleton (v:Fin n→ℂ) (S:Finset (Fin n)):
    (∑D∈S.powersetCard 1,∏i∈D,v i)=∑i∈S,v i:=by
  induction S using Finset.induction with
  | empty=>rw [Finset.powersetCard_eq_empty.mpr (by simp)];simp
  | @insert i S hi ih=>
    have h:=layer_add (fun _=>1) v S 0 0 hi
    simp [layer,ih] at h
    rw [Finset.sum_insert hi,add_comm]
    exact h

theorem outer_pair (v:Fin n→ℂ) (S:Finset (Fin n)):
    (∑D∈S.powersetCard 2,∏i∈D,v i)=((∑i∈S,v i)^2-∑i∈S,v i^2)/2:=by
  induction S using Finset.induction with
  | empty=>rw [Finset.powersetCard_eq_empty.mpr (by simp)];simp
  | @insert i S hi ih=>
    have h:=layer_add (fun _=>1) v S 1 0 hi
    simp [layer,outer_singleton] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h,ih]
    ring

theorem polynomial_pair (x:Rows n p) (z:RankPlane p):
    polynomialLayer 1 x z 1+polynomialLayer 1 x z 2 =
    ((∑i,jetQuartic 1 x z i)+((∑i,jetCubic x z i)^2 - ∑i, jetCubic x z i^2)/2)*gaussCF x z:=by
  simp only [polynomialLayer,baseCorrection,if_true,if_neg (by decide:(2:ℕ)≠1),←Finset.sum_mul,
    outer_singleton,outer_pair,add_mul]

#print axioms polynomial_pair

end SelfNormalized.TwoRunBounds
end
