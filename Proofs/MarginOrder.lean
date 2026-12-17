import PopulationResults
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments Real Finset RowCoefficient RetainedJoin PopulationAssembly
open scoped BigOperators Matrix

private theorem sameFlat {α β:Type*} {xs:List α} {f g:α→List β} (h:∀a∈xs,f a=g a):xs.flatMap f=xs.flatMap g:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.flatMap_cons];rw [h x (by simp),ih (fun a ha=>h a (by simp [ha]))]

private theorem jetAgree {p} (u v:Jet p) (k d:ℕ) (h:∀i≤d,u i=v i):jetPow u k d=jetPow v k d:=by
  induction k generalizing d with
  | zero=>rfl
  | succ k ih=>
    unfold jetPow prodJet
    apply sameFlat
    intro a ha
    have hd:a≤d:=by have:=List.mem_range.mp ha;omega
    rw [h a hd,ih (d-a) (fun b hb=>h b (hb.trans (Nat.sub_le _ _)))]

theorem coefficientOrderStable {p s j} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (B:Set (Vec p))
    (js:j<s):signedCoefficient P A B (s+1) j=signedCoefficient P A B s j:=by
  have eq:edgeJet P (s+1) j=edgeJet P s j:=by
    unfold edgeJet
    apply sameFlat
    intro k _
    apply congrArg _
    apply jetAgree
    intro i ij
    simp [cumulantCorrection,show i<s by omega,show i<s+1 by omega]
  simp only [signedCoefficient,eq]

theorem expansionNext {p s} {n:ℕ} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (B:Set (Vec p)) (ss:0<s):
    expansion P A B (s+1) n=expansion P A B s n+((√n)⁻¹)^s*signedCoefficient P A B (s+1) s:=by
  have e:s-1+1=s:=by omega
  simp only [expansion,Nat.add_sub_cancel]
  rw [←e,Finset.sum_range_succ,e]
  rw [add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have:=mem_range.mp hi
  rw [coefficientOrderStable P A B (by omega : i+1<s)]

theorem boundedOrderStep {p s n:ℕ} (ss:0<s)(hn:0<n)(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (B:Set (Vec p)) {r M κ K:ℝ}(lo:(s+1+1:ℕ)≤r)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (std:standardRows P)(mom:momentBound P r M)(sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j)(rect:isRectangle B):
    |expansion P A B (s+1) n-expansion P A B s n|≤coarseH (s+1) κ M*(wScale n p)^s:=by
  rw [expansionNext P A B ss,add_sub_cancel_left]
  have h:=retainedPopulationCoefficients hn hp P A B lo m0 kp Kp std mom sp fac rect (Nat.lt_succ_self s)
  have e:0≤coarseH (s+1) κ M:=coarseH_nonneg _ _ m0
  have t:√(gaussianBoundary A B 0)≤1:=by simpa using sqrt_le_sqrt (show gaussianBoundary A B 0≤1 from MeasureTheory.measureReal_le_one)
  have wp:0≤wScale n p:=by rw [←CutProjection.population_cubic_identity hn hp];dsimp [CutProjection.paperX];positivity
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg wp s)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left t e

theorem coarseLogfree {p s n:ℕ} (hn:0<n)(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (B:Set (Vec p)) {r M κ K:ℝ}(lo:(s+1:ℕ)≤r)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (std:standardRows P)(mom:momentBound P r M)(sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j)(rect:isRectangle B)(hw:1≤wScale n p):
    |rectangleMass P n B-expansion P A B s n|≤
    (2*(1+(s-1:ℕ)*coarseH s κ M))*(wScale n p)^s:=by
  have w1:1≤(wScale n p)^s:=one_le_pow₀ hw
  have el:=coarse_population (n:=n) P A B s 0 ((wScale n p)^s) 0 1 (coarseH s κ M)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith) (coarseH_nonneg s κ m0)
    (fun j hj=>coarsePopulationCoef hn hp P A B lo m0 kp Kp std mom sp fac rect (by have:=mem_range.mp hj;omega))
  simpa only [inv_one,show (1:ℝ)+1=2 by norm_num,zero_mul,add_zero] using el
end SelfNormalized.Manuscript
