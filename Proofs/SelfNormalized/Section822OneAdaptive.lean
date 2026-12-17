import SelfNormalized.Section822OneCapped
import SelfNormalized.Section822OneNoise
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


/-- The width stays inside the conditional probability. There is no
deterministic margin, nor a requirement on either observed score. -/
theorem adaptive_ranks4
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
        (sample ν n).real (certain4 P A s L W x) ≤ strictSecondRank ν x ∧
        weakSecondRank ν x ≤ (sample ν n).real (possible4 P A s L W x):=by
  obtain ⟨C,cp',law⟩:=two_pass4_noise wt match3 kp up cp gap ep eu mn L
  refine ⟨C,cp',?_⟩
  intro n p _ _ P A data fac s sp sb cent
  obtain ⟨W,cw,e⟩:=law n p P A data fac s sp.le cent
  obtain ⟨V,cv,v⟩:=conditional_cost cw
  refine ⟨V,W,cv,cw,?_⟩
  intro x
  let R:=fun y:Rows n p=>cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score y)
  let D:=|leftFit ν x (R x)-outerVal4 P A s L x|
  let E:=fun w=>|leftFit ν (resample x w) (R (resample x w))-innerVal4 P A s L x w|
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
    let T:=above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (innerVal4 P A s L x w)
    change T+W (x,w)<early4 P A s L x at hw
    have t:refittedRank ν x w≤T+E w:=(capped_rank ν (resample x w) sb).2
    change refittedRank ν x w<outerRank ν x
    linarith only [t,paid w,hw,r.1]
  · refine measureReal_mono ?_
    intro w hw
    let T:=below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)) (innerVal4 P A s L x w)
    change refittedRank ν x w≤outerRank ν x at hw
    have t:T-E w≤refittedRank ν x w:=(capped_rank ν (resample x w) sb).1
    change T≤late4 P A s L x+W (x,w)
    linarith only [t,paid w,hw,r.2]

end OrdinaryWildThreeHalves.EvenFit.One
