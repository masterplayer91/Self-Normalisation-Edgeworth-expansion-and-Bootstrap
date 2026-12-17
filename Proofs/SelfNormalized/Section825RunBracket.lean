import SelfNormalized.Section825RunTrial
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

theorem trial_bracket {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {E S:Set X} (em:MeasurableSet E) {lo hi:X→ℝ} (li:Integrable lo Q) (ui:Integrable hi Q)
    {J v l u e:ℝ} (jn:0≤J)
    (ll:|(∫w,lo w ∂Q)-l|≤e) (uu:|(∫w,hi w ∂Q)-u|≤e)
    (test:∀w,lo w≤E.indicator (fun _=>(1:ℝ)) w+S.indicator (fun _=>J) w ∧
      E.indicator (fun _=>(1:ℝ)) w≤hi w+S.indicator (fun _=>J) w)
    {d:ℝ} (low:v-d≤l) (high:u≤v+d):
    |Q.real E-v|≤d+e+J*Q.real S:=by
  let T:=toMeasurable Q S
  have mt:MeasurableSet T:=measurableSet_toMeasurable _ _
  have i:Integrable (E.indicator (fun _=>(1:ℝ))) Q:=(integrable_const _).indicator em
  have j:Integrable (T.indicator (fun _=>J)) Q:=(integrable_const _).indicator mt
  have dom (w:X):S.indicator (fun _=>J) w≤T.indicator (fun _=>J) w:=by
    by_cases b:w∈S
    · rw [indicator_of_mem b,indicator_of_mem (subset_toMeasurable Q S b)]
    by_cases c:w∈T <;>simp [Set.indicator,b,c,jn]
  have l₁:=integral_mono li (i.add j) (fun w=>(test w).1.trans (add_le_add le_rfl (dom w)))
  have u₁:=integral_mono i (ui.add j) (fun w=>(test w).2.trans (add_le_add le_rfl (dom w)))
  have id:Q.real T=Q.real S:=by unfold T Measure.real;rw [measure_toMeasurable]
  simp only [Pi.add_apply] at l₁ u₁
  rw [integral_add i j,integral_indicator em,integral_indicator mt,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul,id] at l₁
  rw [integral_add ui j,integral_indicator em,integral_indicator mt,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul,id] at u₁
  rw [abs_le]
  constructor<;>linarith [(abs_le.mp ll).1,(abs_le.mp uu).2]

variable [NeZero p] [NeZero n] {J K d U B C b:ℝ} {m:ℕ}

/-- Deterministic Fourier brackets on the actual recomputed cube.
There is no probability assertion in this hypothesis. A bounded
overshoot J is permitted on the scatter exception. -/
def CubeBrackets (a U:ℝ) (m:ℕ) (d J B:ℝ) (x:Rows n p) (ν:ProbabilityMeasure ℝ)
    (b v:ℝ):Prop:=
  ∃(μ:Measure (RankPlane p)), SigmaFinite μ ∧
    ∃g f:RankPlane p→ℂ,spectralWeight μ a m n U g ∧ spectralWeight μ a m n U f ∧
    v-B*sixthWidth x≤prediction μ g ν x ∧ prediction μ f ν x≤v+B*sixthWidth x ∧
    ∀w,let E:={w|rawRank (weighted x w)≤b}
       let j:=(scatterBad x d).indicator (fun _=>J) w
       trial μ g x w≤E.indicator (fun _=>(1:ℝ)) w+j ∧
       E.indicator (fun _=>(1:ℝ)) w≤trial μ f x w+j

theorem rank_from_brackets {x:Rows n p} (kn:0≤K) (dp:0<d) (jn:0≤J)
    (size:∑i,normalizedSize x i^2≤K) (reg:thirdRegular a C U m x)
    (law:ν=runOneLaw ∨ ν=runTwoLaw) {v:ℝ} (br:CubeBrackets a U m d J B x ν b v):
    |fittedRankCDF ν x b-v| ≤ (B+C+J*scatterCost p K d)*sixthWidth x:=by
  obtain ⟨μ,sf,g,f,wg,wf,l,h,test⟩:=br
  letI:SigmaFinite μ:=sf
  obtain ⟨gi,gl⟩:=conditional_trial reg law wg
  obtain ⟨fi,fh⟩:=conditional_trial reg law wf
  have mm:MeasurableSet {w|rawRank (weighted x w)≤b}:=
    measurableSet_le (raw_rank_measurable.comp (show Measurable (weighted x) by
      unfold weighted;fun_prop)) measurable_const
  refine (trial_bracket mm gi fi jn gl fh test l h).trans ?_
  have e:=conditional_scatter x kn dp size law
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left e jn)).trans_eq (by ring)

#print axioms rank_from_brackets

end SelfNormalized.TwoRunBounds
end
