import SelfNormalized.Section816Coverage

open Real MeasureTheory Set
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1600000
variable {n p:ℕ} [NeZero p] {η a:ℝ}

/-- Only the two deterministic evaluations of the calibration curve that
can displace the requested level in the indicated direction are needed. -/
theorem double_bracket (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (ep:0<η) {b d:ℝ} (bl:η/2≤b) (bd:b≤d) (du:d≤1-η/2)
    (lo:calib ν x b<a) (hi:a≤calib ν x d) :
    b ≤ calibLevel ν η x a ∧ calibLevel ν η x a ≤ d := by
  let S:={t∈Icc (η/2) (1-η/2)|a≤calib ν x t}
  have hd:d∈S:=⟨⟨bl.trans bd,du⟩,hi⟩
  have non:S.Nonempty:=⟨d,hd⟩
  have bound:∀t∈S,b≤t:=by
    intro t ht
    by_contra! tb
    exact not_le_of_gt lo (ht.2.trans (cal_mono ν x
      ((half_pos ep).trans_le ht.1.1) tb.le (by linarith)))
  unfold calibLevel levelInv
  rw [if_pos non]
  exact ⟨le_csInf non bound,csInf_le ⟨b,bound⟩ hd⟩

/-- A bound with no auxiliary rank or factory hypotheses, valid for
discrete weights as well. The last probability still has to be priced. -/
theorem double_two_ranks {M κ K B:ℝ} (kp:0<κ) (ord:κ≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ),
    dataClass P M κ K → weightClass ν B → ∀a∈Icc η (1-η),∀ r : ℝ, 0 ≤ r → r ≤ η/2 →
    |doubleCoverage (n:=n) P ν η a - a| ≤ C * min 1 (rate n p) + r +
      (sample P n).real {x|a≤calib ν x (a-r) ∨ calib ν x (a+r)<a} := by
  obtain ⟨C,cp,cov⟩:=theorem_4_1_ordinary_wild_coverage M κ K B (η/2) kp ord (half_pos ep) (by linarith)
  refine ⟨C,cp,?_⟩
  intro n p _ _ P ν data weight a ha r rn ru
  let E:Set (Rows n p):={x|a≤calib ν x (a-r) ∨ calib ν x (a+r)<a}
  let μ:=sample P n
  let Y:Set (Rows n p):=doubleTest ν η a
  let X:=fun b=>{x:Rows n p|score x≤quantile (fitCDF ν x) b}
  have bl:η/2≤a-r:=by linarith only [ha.1,ru]
  have du:a+r≤1-η/2:=by linarith only [ha.2,ru]
  have bd:a-r≤a+r:=by linarith only [rn]
  have q (x:Rows n p) (hx:x∉E):=
    double_bracket ν x ep bl bd du
      (lt_of_not_ge (fun t=>hx (Or.inl t))) (le_of_not_gt (fun t=>hx (Or.inr t)))
  have lower:X (a-r) ⊆ Y ∪ E:=by
    intro x hx
    by_cases h:x∈E
    · exact Or.inr h
    exact Or.inl (le_trans hx (quantile_fitCDF_mono ν x ((half_pos ep).trans_le bl)
       (q x h).1 ((q x h).2.trans (by linarith))))
  have upper:Y ⊆ X (a+r) ∪ E:=by
    intro x hx
    by_cases h:x∈E
    · exact Or.inr h
    exact Or.inl (le_trans hx (quantile_fitCDF_mono ν x
      (((half_pos ep).trans_le bl).trans_le (q x h).1) (q x h).2 (by linarith)))
  have b₁:μ.real (X (a-r)) ≤ μ.real Y+μ.real E:=
    (measureReal_mono lower).trans (measureReal_union_le ..)
  have b₂:μ.real Y ≤ μ.real (X (a+r))+μ.real E:=
    (measureReal_mono upper).trans (measureReal_union_le ..)
  have l:= (abs_le.mp (cov n p P ν data weight (a-r) ⟨bl,bd.trans du⟩)).1
  have h:= (abs_le.mp (cov n p P ν data weight (a+r) ⟨bl.trans bd,du⟩)).2
  change _ ≤ μ.real (X (a-r)) - (a-r) at l
  change μ.real (X (a+r)) - (a+r) ≤ _ at h
  change |μ.real Y-a| ≤ C * min 1 (rate n p) + r + μ.real E
  exact abs_le.mpr ⟨by linarith only [l,b₁],by linarith only [h,b₂]⟩
end OrdinaryWildThreeHalves.Section811.Bridge
