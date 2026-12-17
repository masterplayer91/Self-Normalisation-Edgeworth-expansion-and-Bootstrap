import SelfNormalized.Section822RankSignedJoint

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



open Section811.Bridge

def certainSigned [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|late4 P A s L (resample x w) + W (x,w) < early4 P A s L x}

def possibleSigned [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|early4 P A s L (resample x w) ≤ late4 P A s L x + W (x,w)}

theorem capped_signed {d:ℝ} (dn:0≤d) (t:ℝ): |cappedPoint (-d) d t|≤d:=
  abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self dn) (min_le_left ..)⟩

theorem signed_ranks
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (N:ℕ) (Y L:ℝ) (ln:0≤L):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → p≤N →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀r:ℝ, 0≤r → |r|≤Y → curve A r∈Icc η (1-η) →
    let s:= -topRadius n p L
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀x, early4 P A s L x-V x ≤ outerRank ν x ∧ outerRank ν x ≤ late4 P A s L x+V x ∧
        (sample ν n).real (certainSigned P A s L W x) ≤ strictSecondRank ν x ∧
        weakSecondRank ν x ≤ (sample ν n).real (possibleSigned P A s L W x):=by
  obtain ⟨C,cp',law⟩:=signed_two_pass4 wt match3 kp up cp gap ep eu mn N Y L
  refine ⟨C,cp',?_⟩
  intro n p _ _ P A data dim fac r rp ry cent s
  have top:0≤topRadius n p L:=mul_nonneg ln (sqrt_nonneg _)
  have sb:s≤topRadius n p L:=neg_le_self top
  obtain ⟨W,cw,e⟩:=law n p P A data dim fac r rp ry cent
  obtain ⟨V,cv,v⟩:=conditional_cost cw
  refine ⟨V,W,cv,cw,?_⟩
  intro x
  let R:=fun y:Rows n p=>cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score y)
  let D:=|leftFit ν x (R x)-outerVal4 P A s L x|
  let E:=fun w=>|leftFit ν (resample x w) (R (resample x w))-outerVal4 P A s L (resample x w)|
  have paid(w):D+E w≤W (x,w):=by
    exact e x w _ _ (capped_signed top _) (capped_signed top _)
  have r:early4 P A s L x-D≤outerRank ν x ∧ outerRank ν x ≤ late4 P A s L x+D:=
    capped_rank ν x sb
  have d:D≤V x:=by
    refine conditional_envelope x (cv.nn x) (v x) ?_
      (fun w=>(le_add_of_nonneg_right (show 0≤E w from abs_nonneg _)).trans (paid w))
    have a:0≤leftFit ν x (R x):=measureReal_nonneg
    have b:leftFit ν x (R x)≤1:=measureReal_le_one
    have c:0≤outerVal4 P A s L x:=le_max_left ..
    have f:outerVal4 P A s L x≤1:=max_le zero_le_one (min_le_left ..)
    exact abs_le.mpr ⟨by linarith only [a,f],by linarith only [b,c]⟩
  refine ⟨(sub_le_sub_left d _).trans r.1,r.2.trans (add_le_add le_rfl d),?_,?_⟩
  · refine measureReal_mono ?_
    intro w hw
    let T:=above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (outerVal4 P A s L (resample x w))
    change T+W (x,w)<early4 P A s L x at hw
    have t:refittedRank ν x w≤T+E w:=(capped_rank ν (resample x w) sb).2
    change refittedRank ν x w<outerRank ν x
    linarith only [t,paid w,hw,r.1]
  · refine measureReal_mono ?_
    intro w hw
    let T:=below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (outerVal4 P A s L (resample x w))
    change refittedRank ν x w≤outerRank ν x at hw
    have t:T-E w≤refittedRank ν x w:=(capped_rank ν (resample x w) sb).1
    change T≤late4 P A s L x+W (x,w)
    linarith only [t,paid w,hw,r.2]


open Section811.Bridge
open DoubleWild

def signedLow [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|late4 P A s L x+V x<η/2 ∨
     (late4 P A s L x+V x<1-η/2 ∧ (sample ν n).real (possibleSigned P A s L W x)<a)}

def signedHigh [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|early4 P A s L x-V x≤η/2 ∨
     (early4 P A s L x-V x≤1-η/2 ∧ (sample ν n).real (certainSigned P A s L W x)≤a)}

/-- Coverage bounds for every level simultaneously, including ties and
scores outside the comparison interval. This bound uses no inverse width. -/
theorem signed_coverage
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (N:ℕ) (Y L:ℝ) (ln:0≤L):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → p≤N →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀r:ℝ, 0≤r → |r|≤Y → curve A r∈Icc η (1-η) →
    let s:= -topRadius n p L
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (signedLow P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (signedHigh P A ν s L η V W a):=by
  obtain ⟨C,cc,h⟩:=signed_ranks wt match3 kp up cp gap ep eu mn N Y L ln
  refine ⟨C,cc,?_⟩
  intro n p _ _ P A data dim fac r rp ry tc s
  obtain ⟨V,W,vc,wc,g⟩:=h n p P A data dim fac r rp ry tc
  refine ⟨V,W,vc,wc,?_⟩
  intro a
  have eu':η<1:=by linarith
  constructor
  · refine measureReal_mono ?_
    intro x hx
    obtain ⟨_,r,_,f⟩:=g x
    refine weak_second_accept ν x ep eu' ?_
    rcases hx with low|⟨bound,below⟩
    · exact Or.inl (lt_of_le_of_lt r low)
    · exact Or.inr ⟨lt_of_le_of_lt r bound,lt_of_le_of_lt f below⟩
  · refine measureReal_mono ?_
    intro x hx
    obtain ⟨r,_,f,_⟩:=g x
    rcases accept_strict_second ν x ep eu' (a:=a) hx with low|⟨bound,below⟩
    · exact Or.inl (r.trans low)
    · exact Or.inr ⟨r.trans bound,f.trans below⟩


end OrdinaryWildThreeHalves.EvenFit.One
