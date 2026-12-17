import SelfNormalized.Section822OneCentered
import SelfNormalized.Section822OneCentering
import SelfNormalized.Section822OneEnvelope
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

open DoubleWild
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube (reference_level)
open SelfNormalized.Specification (matching)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

open Trilinear

section
variable [NeZero p]
def innerVal_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) :=
  centeredFormula P A x w (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))

def certain_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal_centered P A s L x w) + W (x,w) < early4 P A s L x}

def possible_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal_centered P A s L x w) ≤ late4 P A s L x + W (x,w)}

def baseInner_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  centeredCDF P A x w (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))

def adaptiveGap_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  baseInner_centered P A s L x w-baseOuter4 P A s L x

theorem adaptive_gap_eq_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):
    let t:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x)
    let q:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    adaptiveGap_centered P A s L x w=
     (fullCDF P A x q-fullCDF P A x t)+
      (weightedBase P A x w q-randomBase P A x q)+
      (∑i,(w i^2-1)*gramResponse n P A q (outer (x i)))/(n:ℝ):=by
  intro t q
  change centeredCDF P A x w q-fullCDF P A x t=_
  rw [←noise_response,centeredCDF,full_split P A x q,map_add]
  ring

theorem certain_iff_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∈certain_centered P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score x ∧ OrdinaryWildThreeHalves.score (resample x w)≤topRadius n p L ∧
    W (x,w)<baseOuter4 P A s L x ∧ W (x,w)<1 ∧ baseInner_centered P A s L x w + W (x,w)<1 ∧
    adaptiveGap_centered P A s L x w < -W (x,w):=by
  have eq:adaptiveGap_centered P A s L x w < -W (x,w) ↔
      baseInner_centered P A s L x w + W (x,w) < baseOuter4 P A s L x:=by
    unfold adaptiveGap_centered;constructor <;> intro h <;> linarith
  rw [eq]
  exact rank_order wn

theorem excluded_iff_centered (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∉possible_centered P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score (resample x w) ∧ OrdinaryWildThreeHalves.score x≤topRadius n p L ∧
    W (x,w)<baseInner_centered P A s L x w ∧ W (x,w)<1 ∧ baseOuter4 P A s L x + W (x,w)<1 ∧
    W (x,w)<adaptiveGap_centered P A s L x w:=by
  have eq:W (x,w)<adaptiveGap_centered P A s L x w ↔
      baseOuter4 P A s L x + W (x,w) < baseInner_centered P A s L x w:=by
    unfold adaptiveGap_centered;constructor <;> intro h <;> linarith
  simp only [possible_centered,Set.mem_setOf_eq,not_le,eq]
  exact rank_order wn

end

/-- The width stays inside the conditional probability. There is no
deterministic margin, nor a requirement on either observed score. -/
theorem adaptive_ranks_centered
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0<s → s≤topRadius n p L → curve A s∈Icc η (1-η) →
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀x, early4 P A s L x-V x ≤ outerRank ν x ∧ outerRank ν x ≤ late4 P A s L x+V x ∧
        (sample ν n).real (certain_centered P A s L W x) ≤ strictSecondRank ν x ∧
        weakSecondRank ν x ≤ (sample ν n).real (possible_centered P A s L W x):=by
  obtain ⟨C,cp',law⟩:=two_pass4_centered wt match3 kp up cp gap ep eu mn L
  refine ⟨C,cp',?_⟩
  intro n p _ _ P A data fac s sp sb cent
  obtain ⟨W,cw,e⟩:=law n p P A data fac s sp.le cent
  obtain ⟨V,cv,v⟩:=conditional_cost cw
  refine ⟨V,W,cv,cw,?_⟩
  intro x
  let R:=fun y:Rows n p=>cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score y)
  let D:=|leftFit ν x (R x)-outerVal4 P A s L x|
  let E:=fun w=>|leftFit ν (resample x w) (R (resample x w))-innerVal_centered P A s L x w|
  have paid(w):D+E w≤W (x,w):=by
    have u₁:=capped_bounds (t:=OrdinaryWildThreeHalves.score x) sp sb
    have u₂:=capped_bounds (t:=OrdinaryWildThreeHalves.score (resample x w)) sp sb
    exact e x w _ _ u₁.1 u₁.2.1 u₁.2.2 u₂.1 u₂.2.1 u₂.2.2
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
    let T:=above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (innerVal_centered P A s L x w)
    change T+W (x,w)<early4 P A s L x at hw
    have t:refittedRank ν x w≤T+E w:=(capped_rank ν (resample x w) sb).2
    change refittedRank ν x w<outerRank ν x
    linarith only [t,paid w,hw,r.1]
  · refine measureReal_mono ?_
    intro w hw
    let T:=below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (innerVal_centered P A s L x w)
    change refittedRank ν x w≤outerRank ν x at hw
    have t:T-E w≤refittedRank ν x w:=(capped_rank ν (resample x w) sb).1
    change T≤late4 P A s L x+W (x,w)
    linarith only [t,paid w,hw,r.2]

def acceptLow_centered [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|late4 P A s L x+V x<η/2 ∨
     (late4 P A s L x+V x<1-η/2 ∧ (sample ν n).real (possible_centered P A s L W x)<a)}

def acceptHigh_centered [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|early4 P A s L x-V x≤η/2 ∨
     (early4 P A s L x-V x≤1-η/2 ∧ (sample ν n).real (certain_centered P A s L W x)≤a)}

/-- Coverage bounds for every level simultaneously, including ties and
scores outside the comparison interval. This bound uses no inverse width. -/
theorem adaptive_coverage_centered
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0<s → s≤topRadius n p L → curve A s∈Icc η (1-η) →
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (acceptLow_centered P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (acceptHigh_centered P A ν s L η V W a):=by
  obtain ⟨C,cc,h⟩:=adaptive_ranks_centered wt match3 kp up cp gap ep eu mn L
  refine ⟨C,cc,?_⟩
  intro n p _ _ P A data fac s sp sb tc
  obtain ⟨V,W,vc,wc,g⟩:=h n p P A data fac s sp sb tc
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

/-- The Gaussian factor and a valid comparison window are constructed
for every admissible row law. Its lower endpoint is the absolute cube
radius at level η. The double procedure still uses the one-sided score. -/
theorem double_envelope_centered (wt:matching ν B) (kp:0<κ) (ku:κ≤U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M):
    ∃C L:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U →
    ∃A:Matrix (Fin p) (Fin p) ℝ,
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) ∧
    let s:=factorRadius A η
    0<s ∧ s≤topRadius n p L ∧ curve A s=η ∧
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (acceptLow_centered P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (acceptHigh_centered P A ν s L η V W a):=by
  have up:=kp.trans_le ku
  obtain ⟨c,cp,gap⟩:=gap_of_density wt.1
  have w:weightClass ν B:=⟨wt.2.2.1,wt.2.2.2.1,wt.2.1⟩
  let L:=gaussianSaddleCap (η/2)
  have ln:0≤L:=sqrt_nonneg _
  obtain ⟨C,cc,h⟩:=adaptive_coverage_centered w wt.2.2.2.2 kp up cp gap ep eu mn L
  obtain ⟨r,rp,low⟩:=positive_center (M:=M) (κ:=κ) up ep eu
  refine ⟨C,L,cc,?_⟩
  intro n p _ _ P data
  obtain ⟨std,spec⟩:=gaussian_class_from_data P data
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P kp.le spec
  let s:=factorRadius A η
  have he:η∈Icc η (1-η):=⟨le_rfl,by linarith⟩
  have hit:curve A s=η:=reference_level P A std fac ep he
  have tc:curve A s∈Icc η (1-η):=by rw [hit];exact he
  have sp:0<s:=(div_pos rp (root_pos p)).trans_le (low p P A data fac s tc)
  have b:|s|≤L*√(logSize 1 p):=gaussian_central_absolute P A data fac
    (half_pos ep) (by linarith) (Move.central_abs A ep tc)
  have d:logSize 1 p≤logSize n p:=by
    simp only [logSize,Nat.cast_one,log_one]
    linarith only [Real.log_natCast_nonneg n]
  have sb:s≤topRadius n p L:=(le_abs_self s).trans (b.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt d) ln))
  exact ⟨A,fac,sp,sb,hit,h n p P A data fac s sp sb tc⟩

#print axioms double_envelope_centered

end OrdinaryWildThreeHalves.EvenFit.One
