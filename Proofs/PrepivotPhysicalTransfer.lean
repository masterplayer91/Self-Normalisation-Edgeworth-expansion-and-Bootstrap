import SixthPhysicalRank

open MeasureTheory Real Set
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalCube OrdinaryCLT

def physicalRankEvent {n p:ℕ}[NeZero n][NeZero p](A B:Rows n p→ℝ→ℝ)(a w:ℝ):Set (Rows n p):=
  {x|maximum .absolute x≤factorRadius (sampleFactor x) (a-A x a-B x a+w*sixthPrice x)}

private theorem shifted_level_window {η a u w A B s:ℝ}(ep:0<η)(lo:η≤a)(hi:a≤1-η)
    (aA:|A|≤u)(aB:|B|≤u)(sw:|s|≤w)(su:u≤η/16)(ww:w≤η/16):
    a-A-B+s∈Icc (η/2) (1-η/2):=by
  have l1:=abs_le.mp aA;have l2:=abs_le.mp aB;have l3:=abs_le.mp sw
  exact ⟨by linarith only [ep,lo,l1.2,l2.2,l3.1,su,ww],by linarith only [ep,hi,l1.1,l2.1,l3.2,su,ww]⟩

/-- Bracket the actual double empirical coverage by two *single-sample*,
non-bootstrap physical events. Neither event contains resampling frequencies
or random resampling quantiles in its threshold. Both evaluate the same
fitted coefficients on the original sample. -/
theorem prepivot_physical_transfer {p:ℕ}[NeZero p]{η C:ℝ}(ep:0<η)(cp:0≤C):
    ∃δ:ℝ,0<δ ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p)(M:ℝ)(mom:momentBound P 6 M)(a:ℝ)(ac:a∈Icc η (1-η))
      (A B:Rows n p→ℝ→ℝ)(Z:Set (Rows n p))(D E center:ℝ),
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    μ.real Z≤D/(n:ℝ)^2 →
    (∀x∉Z,sixthPrice x≤δ →
      (∀j,(sampleFactor x*(sampleFactor x).transpose) j j=1) ∧
      ScaledRankChart (A x) η (C*sqrt (sixthPrice x)) ∧ ScaledRankChart (B x) η (C*sqrt (sixthPrice x)) ∧
      (∀t∈Icc (η/2) (1-η/2),|fittedCubeCDF x (radiusCDF (sampleFactor x)) t-(t+A x t)|≤C*sixthPrice x) ∧
      (∀t∈Icc (η/2) (1-η/2),|empirical x {y|empiricalRank y≤t}-(t+B x t)|≤C*sixthPrice x)) →
    (center-μ.real (physicalRankEvent A B a (-(sixthRankWidth C)))≤E/(n:ℝ)^2 ∧
      μ.real (physicalRankEvent A B a (sixthRankWidth C))-center≤E/(n:ℝ)^2) →
    |coverage P (prepivot (n:=n)) a-center|≤(E+D+(1+(p:ℝ)*M)/δ)/(n:ℝ)^2:=by
  obtain ⟨δ,dp,gate⟩:=sixth_rank_gate ep cp
  refine ⟨δ,dp,?_⟩
  intro n _ P M mom a ac A B Z D E center μ exc fit sides
  let bad:=Z∪{x:Rows n p|δ≤sixthPrice x}
  have cost:μ.real bad≤(D+(1+(p:ℝ)*M)/δ)/(n:ℝ)^2:=by
    rw [add_div];exact (measureReal_union_le _ _).trans (add_le_add exc (sixthPrice_tail P mom dp))
  let ev:={x:Rows n p|prepivot x a}
  let L:=physicalRankEvent A B a (-(sixthRankWidth C))
  let U:=physicalRankEvent A B a (sixthRankWidth C)
  have link (x:Rows n p)(nb:x∉bad): (x∈L → x∈ev) ∧ (x∈ev → x∈U):=by
    have hb:x∉Z ∧ ¬δ≤sixthPrice x:=not_or.mp nb
    have jp:=sixthPrice_pos x
    have jd: sixthPrice x≤δ:=(lt_of_not_ge hb.2).le
    have sm:=gate _ jp.le jd
    obtain ⟨diag,ca,cb,raw,outer⟩:=fit x hb.1 jd
    have inv:=sixth_two_rank_brackets x _ (radius_coordinate_strict (sampleFactor x) diag) _ _ ep ac cp jp sm ca cb raw outer
    let w:=sixthRankWidth C*sixthPrice x
    let T:=a-A x a-B x a
    let G:=radiusCDF (sampleFactor x)
    have hx:w>0:=by dsimp only [w,sixthRankWidth];positivity
    have aa:a∈Icc (η/2) (1-η/2):=⟨by linarith only [ac.1,ep],by linarith only [ac.2,ep]⟩
    have pos(s:ℝ)(absS:|s|≤w):T+s∈Icc (η/2) (1-η/2):=
      shifted_level_window ep ac.1 ac.2 (ca.size a aa) (cb.size a aa) absS (sm.1.trans (min_le_right ..)) sm.2.2
    have m:=pos (-w) (by simp [abs_of_pos hx]);have z:=pos w (by simp [abs_of_pos hx])
    have rm:=radius_coordinate_order (sampleFactor x) diag x (half_pos ep) ((half_pos ep).trans_le m.1) m.2
    have rp:=radius_coordinate_order (sampleFactor x) diag x (half_pos ep) ((half_pos ep).trans_le z.1) z.2
    change (G (maximum .absolute x)≤T-w → prepivot x a) ∧ (prepivot x a → G (maximum .absolute x)<T+w) at inv
    constructor
    · intro h
      change maximum .absolute x≤factorRadius (sampleFactor x) (T+(-sixthRankWidth C)*sixthPrice x) at h
      rw [neg_mul] at h
      simpa only [sub_eq_add_neg] using inv.1 (by simpa only [sub_eq_add_neg,G] using rm.1.mpr h)
    · intro h
      exact (rp.2.mp (inv.2 h)).le
  have lo:L⊆ev∪bad:=by intro x hx;by_cases b:x∈bad;exact Or.inr b;exact Or.inl ((link x b).1 hx)
  have hi:ev⊆U∪bad:=by intro x hx;by_cases b:x∈bad;exact Or.inr b;exact Or.inl ((link x b).2 hx)
  have lowe:μ.real L≤μ.real ev+(D+(1+(p:ℝ)*M)/δ)/(n:ℝ)^2:=
    (measureReal_mono lo).trans ((measureReal_union_le _ _).trans (add_le_add_left cost _))
  have hie:μ.real ev≤μ.real U+(D+(1+(p:ℝ)*M)/δ)/(n:ℝ)^2:=
    (measureReal_mono hi).trans ((measureReal_union_le _ _).trans (add_le_add_left cost _))
  change center-μ.real L≤E/(n:ℝ)^2 ∧ μ.real U-center≤E/(n:ℝ)^2 at sides
  change |μ.real ev-center|≤_
  rw [show E+D+(1+(p:ℝ)*M)/δ=E+(D+(1+(p:ℝ)*M)/δ) by ring,add_div]
  exact abs_le.mpr ⟨by linarith only [lowe,sides.1],by linarith only [hie,sides.2]⟩

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_physical_transfer
