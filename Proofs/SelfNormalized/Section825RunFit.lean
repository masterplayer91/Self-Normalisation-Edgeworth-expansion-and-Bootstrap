import SelfNormalized.Section825RunBracket
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open SelfNormalized.Specification (momentBound)

variable [NeZero p] [NeZero n] {J K D U B C b η A:ℝ} {m:ℕ}

/-- Brackets and regularity of their proposed coefficients. All tests
can be chosen afresh at each design, run and level. -/
def CubeFit (c U:ℝ) (m:ℕ) (D J A B:ℝ) (x:Rows n p) (η a:ℝ) (h₀ h₁:ℝ→ℝ):Prop:=
  ∀(ν:ProbabilityMeasure ℝ)(r:ℝ),runPair ν r →
    let h:=fun t=>h₀ t+r*h₁ t
    |h a|≤A*tensorScale x ∧
    (∀b∈Icc (η/2) (1-η/2), |h b-h a|≤A*tensorScale x*|b-a|) ∧
    ∀b∈Icc (η/2) (1-η/2), CubeBrackets c U m D J B x ν b (b+h b)

theorem brackets_to_rank {x:Rows n p} {c:ℝ} {h₀ h₁:ℝ→ℝ}
    (kn:0≤K) (dp:0<D) (jn:0≤J) (an:0≤A)
    (size:∑i,normalizedSize x i^2≤K) (reg:thirdRegular c C U m x)
    (fit:CubeFit c U m D J A B x η a h₀ h₁):
    RankExpansion x η a (sixthWidth x) (A*scaleFactor K)
      (B+C+J*scatterCost p K D) h₀ h₁:=by
  intro ν r law
  obtain ⟨z,l,k⟩:=fit ν r law
  have b:=mul_le_mul_of_nonneg_left (tensorScale_le x kn size) an
  rw [←mul_assoc] at b
  have e:ν=runOneLaw ∨ ν=runTwoLaw:=law.elim (fun h=>.inl h.1) (fun h=>.inr h.1)
  exact ⟨z.trans b,fun t ht=>(l t ht).trans (mul_le_mul_of_nonneg_right b (abs_nonneg _)),
    fun t ht=>rank_from_brackets kn dp jn size reg e (k t ht)⟩

theorem fourier_failure (P:RowLaw p) {c:ℝ} (kn:0≤K) (dp:0<D)
    (jn:0≤J) (an:0≤A) (η a B C U δ:ℝ) (m:ℕ) (h₀ h₁:Rows n p→ℝ→ℝ):
    let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    Q.real {x|sixthWidth x≤δ ∧ ¬RankExpansion x η a (sixthWidth x)
      (A*scaleFactor K) (B+C+J*scatterCost p K D) (h₀ x) (h₁ x)}≤
      (Q.real {x|K≤∑i,normalizedSize x i^2}+Q.real {x|¬thirdRegular c C U m x})+
      Q.real {x|(∑i,normalizedSize x i^2)≤K ∧ sixthWidth x≤δ ∧
        ¬CubeFit c U m D J A B x η a (h₀ x) (h₁ x)}:=by
  intro Q
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (measureReal_union_le ..) le_rfl))
  intro x bad
  by_cases big:K≤∑i,normalizedSize x i^2
  · exact Or.inl (Or.inl big)
  by_cases good:thirdRegular c C U m x
  · have k:=(lt_of_not_ge big).le
    exact Or.inr ⟨k,bad.1,fun fit=>bad.2 (brackets_to_rank kn dp jn an k good fit)⟩
  exact Or.inl (Or.inr good)

#print axioms brackets_to_rank
#print axioms fourier_failure

end SelfNormalized.TwoRunBounds
end
