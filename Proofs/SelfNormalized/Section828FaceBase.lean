import SelfNormalized.Section827JoinPopulation
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows correl)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}
variable {T D C H B η V:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

/-- The unshifted smoothed rank test, in synthesis form, using the
same scatter origin and kernel as the common correction. -/
def faceTrial (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  (synthesis volume (translate (center d₀) (jetBand w χ d₀ (a,0))) (point x)).re

theorem face_eq [NeZero n] (hn:0≤H)
    (sm:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))) :
    faceTrial w χ d₀ a = trial (center d₀) (boxProfile w χ (chartWidth d₀ a)) := by
  funext x
  have eq:jetBand w χ d₀ (a,0)=scatterWeight 4 n (boxProfile w χ (chartWidth d₀ a)):=by
    simp [jetBand]
  rw [faceTrial,eq,shifted,smoothBand_synthesis hn sm,trial]

theorem face_unit [NeZero n] (hn:0≤H)
    (sm:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (q:KernelLaw n T w K) (clip:∀v,χ v∈Icc (0:ℝ) 1) (x:Rows n p):
    faceTrial w χ d₀ a x∈Icc (0:ℝ) 1:=by
  rw [face_eq hn sm]
  exact trial_unit q clip _ _

/-- The same kernel and the same scatter cutoff appear at every width.
Thus box inclusion is preserved even for scatter points outside the chart. -/
theorem face_mono (q:KernelLaw n T w K) (clip:∀v,χ v∈Icc (0:ℝ) 1)
    {ψ φ:ScatterSpace p→NumSpace p} (h:ψ≤φ) (z:RankPlane p) (x:Rows n p):
    trial z (boxProfile w χ ψ) x ≤ trial z (boxProfile w χ φ) x := by
  rw [trial,trial,box_identity q,box_identity q]
  refine mul_le_mul_of_nonneg_left ?_ (clip _).1
  exact setIntegral_mono_set (q.shift _).1.integrableOn (ae_of_all _ fun _=>q.nn _)
    (ae_of_all _ fun _ hx=>Icc_subset_Icc (neg_le_neg (h _)) (h _) hx)

theorem face_sandwich [NeZero n] (hn:0≤H)
    (sm:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (q:KernelLaw n T w K) (clip:∀v,χ v∈Icc (0:ℝ) 1) (x:Rows n p):
    trial (center d₀) (lower w χ d₀ a) x ≤ faceTrial w χ d₀ a x ∧
    faceTrial w χ d₀ a x ≤ trial (center d₀) (upper w χ d₀ a) x := by
  rw [face_eq hn sm]
  have h : 0 ≤ 1/(n:ℝ)^2:=by positivity
  exact ⟨face_mono q clip (ψ:=inset n (chartWidth d₀ a)) (φ:=chartWidth d₀ a)
    (fun _ _=>sub_le_self _ h) _ _,face_mono q clip (ψ:=chartWidth d₀ a)
    (φ:=outset n (chartWidth d₀ a)) (fun _ _=>le_add_of_nonneg_right h) _ _⟩

/-- Two sandwich inequalities imply an absolute-error estimate before
integration. The exceptional set is charged once. -/
theorem face_l1 {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {E S:Set X} (se:MeasurableSet S) {lo hi f:X→ℝ} (li:Integrable lo Q) (ui:Integrable hi Q)
    {δ:ℝ} (test:∀x,lo x≤E.indicator (fun _=>(1:ℝ)) x+δ+S.indicator (fun _=>1) x ∧
      E.indicator (fun _=>(1:ℝ)) x≤hi x+δ+S.indicator (fun _=>1) x)
    (sand:∀x,lo x≤f x ∧ f x≤hi x):
    (∫x,|E.indicator (fun _=>(1:ℝ)) x-f x| ∂Q) ≤
      (∫x,hi x ∂Q)-(∫x,lo x ∂Q)+δ+Q.real S:=by
  have si:Integrable (S.indicator (fun _=>(1:ℝ))) Q:=(integrable_const _).indicator se
  have di:Integrable (fun x=>hi x-lo x+δ) Q:=(ui.sub li).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _=>abs_nonneg _) (di.add si) ?_).trans_eq ?_
  · filter_upwards with x
    change |_ - f x| ≤ hi x-lo x+δ+S.indicator (fun _=>(1:ℝ)) x
    rw [abs_le]
    constructor <;>linarith only [(test x).1,(test x).2,(sand x).1,(sand x).2]
  have eq : (∫x,hi x-lo x+δ ∂Q) = (∫x,hi x ∂Q)-(∫x,lo x ∂Q)+δ:=by
    have add := integral_add (ui.sub li) (integrable_const δ)
    refine add.trans ?_
    simp only [Pi.sub_apply,integral_sub ui li,integral_const,measureReal_univ_eq_one,one_smul]
  refine (integral_add di si).trans ?_
  rw [eq]
  exact congrArg (_+·) (integral_indicator_one (μ:=Q) se)

#print axioms face_l1
#print axioms face_sandwich

end SelfNormalized.TwoRunBounds.Pop
end
