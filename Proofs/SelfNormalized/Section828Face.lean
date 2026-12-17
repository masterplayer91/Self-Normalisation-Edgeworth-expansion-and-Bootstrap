import SelfNormalized.Section828FaceBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows correl)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}
variable [NeZero p] {T D C H B η V:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}


theorem face_gap [NeZero n] (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (vp:0<V) (lip:JetLip w χ η (damping b ρ) V d₀) (ep:0<η)
    (le:1/(n:ℝ)^2≤η/(16*p)) (ha:a∈Icc η (1-η)):
    upperPrediction P w χ d₀ a - lowerPrediction P w χ d₀ a ≤
      2*slope P (damping b ρ) V/(n:ℝ)^2:=by
  let d:=1/(n:ℝ)^2
  have dn:0≤d:=by unfold d;positivity
  have eq:lowerPrediction P w χ d₀ a=value P w χ d₀ (a,-d):=by
    unfold lowerPrediction prediction lower value jetBand inset
    simp only [sub_eq_add_neg,d]
  have eq':upperPrediction P w χ d₀ a=value P w χ d₀ (a,d):=rfl
  have l:=value_shift std hm gap bp ru vp lip ep le ha (s:=-d) (by rw [abs_neg,abs_of_nonneg dn])
  have u:=value_shift std hm gap bp ru vp lip ep le ha (s:=d) (by rw [abs_of_nonneg dn])
  rw [eq,eq',mul_div_assoc]
  linarith only [(abs_le.mp l).1,(abs_le.mp u).2]

/-- The central Fourier test approximates the indicator in L¹, uniformly
over the designs used for the population expansion. The small displacement
between the outer and inner predictions controls this absolute error. -/
theorem uniform_face (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η)
    (dp:0<D) (hn:0≤H) (vp:0<V) (tp:0<T) (ready:ChartReady η D H (correl P) χ) :
    ∃L:ℝ,0<L ∧ ∀n:ℕ,∀[NeZero n],∀(w:NumSpace p→ℂ)(K:NumSpace p→ℝ)(d₀:Rows n p),
    KernelLaw n T w K → d₀∉badScatter P n D → 1/(n:ℝ)^2≤η/(16*p) →
    JetLip w χ η (damping b ρ) V d₀ → ∀a∈Icc η (1-η),
    SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)) →
    (∀x,faceTrial w χ d₀ a x∈Icc (0:ℝ) 1) ∧ Integrable (faceTrial w χ d₀ a) (sample P n) ∧
    (∫x, |({y:Rows n p|rawRank y≤a}:Set _).indicator (fun _=>(1:ℝ)) x - faceTrial w χ d₀ a x|
      ∂sample P n)≤L/(n:ℝ)^2:=by
  have hm3:=third_of_six P M hm
  obtain ⟨C,cp,tr⟩:=uniform_trial std hm3 gap bp ru hn (scatterOrder p)
  obtain ⟨B,bpos,close⟩:=scatter_close P hm (show 0<D/3 by positivity)
  have pos:=slope_pos P (damping_pos bp ru) vp
  refine ⟨2*slope P (damping b ρ) V+2*C+T+B,by positivity,?_⟩
  intro n _ w K d₀ q hd small lip a ha sm
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  obtain ⟨clip,hit,lo,hi⟩:=ready small d₀ near a ha w q.wc q.bd
  refine ⟨face_unit hn sm q clip,?_,?_⟩
  · rw [face_eq hn sm]
    exact (tr n (center d₀) _ sm).1
  have se:MeasurableSet (badScatter P n D):=by
    have hl:Measurable (fun x:Rows n p=>‖scatterEntry (normalizedRows x)-correl P‖):=by
      unfold scatterEntry normalizedRows;fun_prop
    exact (measurableSet_le hl measurable_const).compl
  obtain ⟨li,ll⟩:=tr n (center d₀) (lower w χ d₀ a) lo
  obtain ⟨ui,uu⟩:=tr n (center d₀) (upper w χ d₀ a) hi
  have test:=test_faces q tp.le (ep.trans_le ha.1) (by linarith [ha.2]) dp hd clip hit
  have sand:=face_sandwich hn sm q clip
  refine (face_l1 se li ui test sand).trans ?_
  have z:(sample P n).real (badScatter P n D) ≤B/(n:ℝ)^2:=close n (NeZero.pos n)
  have bound:=face_gap std hm3 gap bp ru vp lip ep small ha
  unfold lowerPrediction upperPrediction at bound
  rw [add_div,add_div,add_div,mul_div_assoc (2:ℝ) C]
  linarith only [z,bound,(abs_le.mp ll).1,(abs_le.mp uu).2]

#print axioms uniform_face

end SelfNormalized.TwoRunBounds.Pop
end
