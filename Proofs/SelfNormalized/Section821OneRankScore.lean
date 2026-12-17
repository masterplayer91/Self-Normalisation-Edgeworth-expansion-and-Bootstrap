import SelfNormalized.Section821OneAffine
import SelfNormalized.Section821OneRanks

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}


open Section811.Bridge
variable {η:ℝ}

def signedGap [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n):=
  let t:=OrdinaryWildThreeHalves.score x
  let q:=OrdinaryWildThreeHalves.score (resample x w)
  (affineRank n P A q (gramDiff P x)-affineRank n P A t (gramDiff P x))+
    (∑i,(w i^2-1)*gramResponse n P A q (outer (x i)))/(n:ℝ)

def lowerScore [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|inside s L x ∧ inside s L (resample x w) ∧ signedGap P A x w < -d}
def upperScore [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|(inside s L x ∧ inside s L (resample x w)) → signedGap P A x w ≤ d}


/-- At a central value of the original affine rank, the signs in the
double procedure are controlled by the unprojected affine difference,
without any centrality assumption on the refitted affine rank. -/
theorem score_rank_interval {M₆:ℝ}
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Section811.dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p→ℝ,Charge (sample P n) V (C*(logSize n p^3/n)) ∧
    ∀x,∀d:ℝ,0<d → d≤1 →
      affineRank n P A (OrdinaryWildThreeHalves.score x) (gramDiff P x)∈Ioo d (1-d) →
      (sample ν n).real (lowerScore P A s L d x)-V x/d ≤ strictSecondRank ν x ∧
      weakSecondRank ν x ≤ (sample ν n).real (upperScore P A s L d x)+V x/d:=by
  obtain ⟨C,cp',law⟩:=two_pass_population wt match3 kp up cp gap ep eu mn an L
  refine ⟨C,cp',?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨W,cw,e⟩:=law n p P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=conditional_cost cw
  refine ⟨V,cv,?_⟩
  intro x d dp du mid
  let R:=affineRank n P A (OrdinaryWildThreeHalves.score x) (gramDiff P x)
  let T:=fun w=>affineRank n P A (OrdinaryWildThreeHalves.score (resample x w))
    (gramDiff P x+gramNoise id x w)
  have eq (w:Vec n):signedGap P A x w=T w-R:=(affine_difference P A _ _ x w).symm
  have u₁:d<R:=mid.1
  have u₂:R<1-d:=mid.2
  have ok (w:Vec n) (a:inside s L x) (f:inside s L (resample x w)):
      |(refittedRank ν x w-outerRank ν x)-(max 0 (min 1 (T w))-R)|≤W (x,w):=by
    have q:=e x w _ _ a.1 a.2.1 a.2.2 f.1 f.2.1 f.2.2
    change |outerRank ν x-max 0 (min 1 R)|+
      |refittedRank ν x w-max 0 (min 1 (T w))|≤W (x,w) at q
    rw [min_eq_right (by linarith : R≤1),max_eq_right (by linarith : 0≤R)] at q
    rw [show ∀a b c d:ℝ,(a-b)-(c-d)=(a-c)-(b-d) by intros;ring]
    exact (abs_sub ..).trans ((add_comm ..).le.trans q)
  have tail:=v x d dp du
  let E:={w|d≤W (x,w)}
  let F:={w|refittedRank ν x w<outerRank ν x}
  let G:={w|refittedRank ν x w≤outerRank ν x}
  have i:lowerScore P A s L d x ⊆ F∪E:=by
    rintro w ⟨a,f,h⟩
    by_cases r:d≤W (x,w)
    · exact Or.inr r
    rw [eq] at h
    have z:max 0 (min 1 (T w)) < R-d:=max_lt (by linarith only [u₁])
      ((min_le_right ..).trans_lt (by linarith only [h]))
    exact Or.inl (show refittedRank ν x w<outerRank ν x by
      linarith only [(abs_le.mp (ok w a f)).2,z,r])
  have j:G⊆upperScore P A s L d x∪E:=by
    intro w hw
    by_cases r:d≤W (x,w)
    · exact Or.inr r
    left
    rintro ⟨a,f⟩
    change refittedRank ν x w≤outerRank ν x at hw
    have z:min 1 (T w) ≤ R+d:=(le_max_right 0 _).trans (by
      linarith only [(abs_le.mp (ok w a f)).1,hw,r])
    rw [eq]
    rcases min_le_iff.mp z with h|h <;> linarith only [u₂,h]
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono i).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl tail))),
    (measureReal_mono j).trans ((measureReal_union_le ..).trans (add_le_add le_rfl tail))⟩

#print axioms score_rank_interval
end OrdinaryWildThreeHalves.EvenFit.One
