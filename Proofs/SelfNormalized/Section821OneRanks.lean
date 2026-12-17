import SelfNormalized.Section821OneFull
import SelfNormalized.Section820Conditional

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

def fullGap [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n):=
  fullFormula P A (resample x w) (OrdinaryWildThreeHalves.score (resample x w))-
    fullFormula P A x (OrdinaryWildThreeHalves.score x)

def lowerFull [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|inside s L x ∧ inside s L (resample x w) ∧ fullGap P A x w < -d}
def upperFull [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|(inside s L x ∧ inside s L (resample x w)) → fullGap P A x w ≤ d}

theorem full_bracket [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (s L:ℝ) (x:Rows n p)
    (W:Vec n→ℝ) (d V:ℝ)
    (tail:(sample ν n).real {w|d≤W w}≤V)
    (ok:∀w,inside s L x → inside s L (resample x w) →
     |(refittedRank ν x w-outerRank ν x)-fullGap P A x w|≤W w):
    (sample ν n).real (lowerFull P A s L d x)-V ≤ strictSecondRank ν x ∧
    weakSecondRank ν x ≤ (sample ν n).real (upperFull P A s L d x)+V:=by
  let E:={w|d≤W w}
  let F:={w|refittedRank ν x w<outerRank ν x}
  let G:={w|refittedRank ν x w≤outerRank ν x}
  have i:lowerFull P A s L d x ⊆ F∪E:=by
    rintro w ⟨u,v,h⟩
    by_cases e:d≤W w
    · exact Or.inr e
    exact Or.inl (show refittedRank ν x w<outerRank ν x by
      linarith only [(abs_le.mp (ok w u v)).2,h,e])
  have j:G⊆upperFull P A s L d x∪E:=by
    intro w hw
    by_cases e:d≤W w
    · exact Or.inr e
    left
    rintro ⟨u,v⟩
    change refittedRank ν x w≤outerRank ν x at hw
    linarith only [(abs_le.mp (ok w u v)).1,hw,e]
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono i).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl tail))),
    (measureReal_mono j).trans ((measureReal_union_le ..).trans (add_le_add le_rfl tail))⟩

/-- The strict and weak ranks of the ordinary double procedure are
bracketed using explicit comparison laws. The conditional loss is at most
V(x)/d for a chosen probability margin d. The two sides use the same V,
simultaneously for every margin, including data-dependent margins. -/
theorem full_rank_interval {M₆:ℝ}
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Section811.dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p→ℝ,Charge (sample P n) V (C*(logSize n p^3/n)) ∧
    ∀x,∀d:ℝ,0<d → d≤1 →
      (sample ν n).real (lowerFull P A s L d x)-V x/d ≤ strictSecondRank ν x ∧
      weakSecondRank ν x ≤ (sample ν n).real (upperFull P A s L d x)+V x/d:=by
  obtain ⟨C,cp',law⟩:=two_pass_full wt match3 kp up cp gap ep eu mn an L
  refine ⟨C,cp',?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨W,cw,e⟩:=law n p P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=conditional_cost cw
  refine ⟨V,cv,?_⟩
  intro x d dp du
  apply full_bracket P A s L x (fun w=>W (x,w)) d _ (v x d dp du)
  intro w a f
  have q:=e x w _ _ a.1 a.2.1 a.2.2 f.1 f.2.1 f.2.2
  unfold refittedRank outerRank fullGap
  rw [show ∀a b c d:ℝ,(a-b)-(c-d)=(a-c)-(b-d) by intros;ring]
  exact (abs_sub ..).trans ((add_comm ..).le.trans q)


#print axioms full_rank_interval

end OrdinaryWildThreeHalves.EvenFit.One
