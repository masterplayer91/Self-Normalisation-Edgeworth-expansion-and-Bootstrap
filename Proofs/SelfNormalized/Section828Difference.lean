import SelfNormalized.Section828Mean
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {D N J K F C A :ℝ} {Mol:NumSpace p→ℝ}

def trialDerivative (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  (n:ℝ)*(faceTrial w χ d₀ (a+1/(n:ℝ)) x-faceTrial w χ d₀ a x)

def compensated (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  {y:Rows n p | twoRun runOneLaw runTwoLaw y a}.indicator (fun _=> (1:ℝ)) x -
    faceTrial w χ d₀ a x + globalMark w χ d₀ a x * trialDerivative w χ d₀ a x

theorem residual_transfer (P:RowLaw p) (ap:0<a) (au:a<1)
    (fi:Integrable (faceTrial w χ d₀ a) (sample P n))
    (fe:(∫x,|({y:Rows n p|rawRank y≤a}:Set _).indicator (fun _=>(1:ℝ)) x-faceTrial w χ d₀ a x|
      ∂sample P n)≤L/(n:ℝ)^2)
    (gi:Integrable (globalMark w χ d₀ a) (sample P n))
    (ge:|cdf P n a-a-(∫x,globalMark w χ d₀ a x ∂sample P n)|≤J/(n:ℝ)^2)
    (slope:Integrable (fun x=>globalMark w χ d₀ a x*(trialDerivative w χ d₀ a x-1)) (sample P n) ∧
      |∫x,globalMark w χ d₀ a x*(trialDerivative w χ d₀ a x-1) ∂sample P n|≤C/(n:ℝ)^2):
    Integrable (compensated w χ d₀ a) (sample P n) ∧
      |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a-
        (∫x,compensated w χ d₀ a x ∂sample P n)|≤(L+J+C)/(n:ℝ)^2:=by
  let Q:=sample P n
  let T:={y:Rows n p|twoRun runOneLaw runTwoLaw y a}
  let E:={y:Rows n p|rawRank y≤a}
  let h:=globalMark w χ d₀ a
  let v:=fun x=>h x*(trialDerivative w χ d₀ a x-1)
  let f:=faceTrial w χ d₀ a
  let i:=T.indicator (fun _=>(1:ℝ))
  let e:=E.indicator (fun _=>(1:ℝ))
  have tm:MeasurableSet T:=by
    have q(ν):Measurable (fun y:Rows n p=>runQuantile ν y a):=
      run_quantile_measurable ν (fun _=>a) measurable_const (fun _=>⟨ap,au⟩)
    exact measurableSet_le raw_rank_measurable (((measurable_const.mul (q runOneLaw)).sub
      (measurable_const.mul (q runTwoLaw))).div_const _)
  have em:MeasurableSet E:=measurableSet_le raw_rank_measurable measurable_const
  have ii:Integrable i Q:=(integrable_const _).indicator tm
  have ei:Integrable e Q:=(integrable_const _).indicator em
  have id1:(∫x,i x ∂Q)=coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a:=by
    unfold i;rw [integral_indicator tm,setIntegral_const,smul_eq_mul,mul_one];rfl
  have id2:(∫x,e x ∂Q)=cdf P n a:=by
    unfold e;rw [integral_indicator em,setIntegral_const,smul_eq_mul,mul_one];rfl
  have err:|(∫x,e x ∂Q)-(∫x,f x ∂Q)|≤L/(n:ℝ)^2:=by
    rw [←integral_sub ei fi]
    exact abs_integral_le_integral_abs.trans fe
  rw [id2] at err
  have u:Integrable (fun x=>i x-f x) Q:=ii.sub fi
  have r:Integrable (fun x=>h x+v x) Q:=gi.add slope.1
  have eq:compensated w χ d₀ a=fun x=>i x-f x+(h x+v x):=by
    funext x
    change i x-f x+h x*trialDerivative w χ d₀ a x=_
    unfold v;ring
  rw [eq]
  refine ⟨u.add r,?_⟩
  change |coverage P _ a-a-(∫x,i x-f x+(h x+v x) ∂Q)|≤_
  rw [integral_add u r,integral_sub ii fi,integral_add gi slope.1,id1,add_div,add_div]
  have se:|∫x,v x ∂Q|≤C/(n:ℝ)^2:=slope.2
  change |cdf P n a-a-(∫x,h x ∂Q)|≤_ at ge
  rw [abs_le] at se ge err ⊢
  constructor <;> linarith only [se,ge,err]

#print axioms residual_transfer

end SelfNormalized.TwoRunBounds.Pop
end
