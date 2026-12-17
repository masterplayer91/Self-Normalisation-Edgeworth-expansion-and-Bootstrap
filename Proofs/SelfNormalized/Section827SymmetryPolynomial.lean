import SelfNormalized.Section827SymmetryProducts
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {f:RankPlane p→ℂ} {s:NumSpace p}

/-- Each unordered pair is evaluated with the smaller row index first.
This fixes the order of the two derivative directions. -/
def sliceCorrection (f:RankPlane p→ℂ) (s:NumSpace p)
    (x:Rows n p) (k:ℕ) (D:Finset (Fin n)):ℂ:=
  if k=1 then ∑i∈D,f (s,0)*jetQuartic 1 x (s,0) i
  else if k=2 then ∑i∈D,∑j∈D,if i<j then slicePair f s x i j else 0
  else 0

theorem correction_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (l:ℕ) (D:Finset (Fin n)) (hd:D.card=l):
    SliceValue (fun t=>scatterWeight m n f (s,t))
      (fun t=>baseCorrection (jetCubic x (s,t)) (jetQuartic 1 x (s,t)) l D)
      (sliceCorrection f s x l D):=by
  by_cases e:l=1
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp (hd.trans e)
    simpa only [baseCorrection,sliceCorrection,if_pos e,Finset.prod_singleton,Finset.sum_singleton]
      using quartic_slice hf hs x i
  by_cases u:l=2
  · obtain ⟨i,j,ij,rfl⟩:=Finset.card_eq_two.mp (hd.trans u)
    have z:i∉({j}:Finset _):=by simp [ij]
    simp only [baseCorrection,sliceCorrection,if_neg e,if_pos u,Finset.prod_insert z,
      Finset.sum_insert z,Finset.prod_singleton,Finset.sum_singleton]
    rcases lt_or_gt_of_ne ij with h|h
    · simpa [h,not_lt.mpr h.le] using cubic_pair_slice hf hs x i j
    simpa [h,not_lt.mpr h.le,mul_comm] using cubic_pair_slice hf hs x j i
  simpa only [baseCorrection,sliceCorrection,if_neg e,if_neg u,mul_zero]
    using (slice_zero hf hs).scale 0

def sliceLayer (f:RankPlane p→ℂ) (s:NumSpace p) (x:Rows n p) (k:ℕ):ℂ:=
  ∑D∈(Finset.univ:Finset (Fin n)).powersetCard k,sliceCorrection f s x k D*gaussCF x (s,0)

theorem polynomial_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p) (l:ℕ):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>polynomialLayer 1 x (s,t) l)
      (sliceLayer f s x l):=by
  unfold polynomialLayer sliceLayer
  refine SliceValue.sum (Y:=fun D t=>baseCorrection (jetCubic x (s,t)) (jetQuartic 1 x (s,t)) l D *
      gaussCF x (s,t)) _ ?_
  intro D hD
  exact (correction_slice hf hs x l D (Finset.mem_powersetCard.mp hD).2).scale (gaussCF x (s,0))

theorem evenPolynomial_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m)
    (x:Rows n p):
    SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>evenPolynomial 1 x (s,t))
      (f (s,0)*gaussCF x (s,0)+sliceLayer f s x 1+sliceLayer f s x 2):=by
  have h:SliceValue (fun t=>scatterWeight m n f (s,t)) (fun t=>gaussCF x (s,t))
      (f (s,0)*gaussCF x (s,0)):=by
    simpa only [one_mul] using (slice_zero hf hs).scale (gaussCF x (s,0))
  exact (h.add (polynomial_slice hf hs x 1)).add (polynomial_slice hf hs x 2)

#print axioms polynomial_slice
#print axioms evenPolynomial_slice

end SelfNormalized.TwoRunBounds
end
