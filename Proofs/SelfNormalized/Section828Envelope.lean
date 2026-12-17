import SelfNormalized.Section828Decide
import SelfNormalized.Section828Band

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {f:Rows n p→ℝ}

/-- A smoothed test with the *same* compensation as the observed decision. -/
def profileCost (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (a:ℝ) (v:Rows n p→ℝ) (x:Rows n p):ℝ:=
  v x-faceTrial w χ d₀ a x+globalMark w χ d₀ a x*trialDerivative w χ d₀ a x

def inside (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (f:Rows n p→ℝ) (x:Rows n p):ℝ:=trial (center d₀) (lower w χ d₀ (f x)) x
def outside (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (f:Rows n p→ℝ) (x:Rows n p):ℝ:=trial (center d₀) (upper w χ d₀ (f x)) x

theorem signed_bracket (P:RowLaw p) (ap:0<a) (au:a<1)
    (dp:0<D) (ep:0<η) (ready:ChartReady (η/2) D H (correl P) χ)
    (q:KernelLaw n T w K) (tn:0≤T) (le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ)))
    (hd:d₀∉badScatter P n D) (fm:Measurable f)
    (fc:∀x, f x ∈ Icc (3*η/4) (1-3*η/4))
    (ci:Integrable (compensated w χ d₀ a) (sample P n))
    (low:let l:=profileCost w χ d₀ a (inside w χ d₀ f)
         Integrable l (sample P n) ∧ -J≤∫x,l x ∂sample P n)
    (high:let h:=profileCost w χ d₀ a (outside w χ d₀ f)
          Integrable h (sample P n) ∧ (∫x,h x ∂sample P n)≤J):
    |(∫x,compensated w χ d₀ a x ∂sample P n) -
     (coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-(sample P n).real {x|rawRank x≤f x})|
       ≤ J+T/(n:ℝ)^2+(sample P n).real (badScatter P n D):=by
  let E:={x:Rows n p|twoRun runOneLaw runTwoLaw x a}
  let F:={x:Rows n p|rawRank x≤f x}
  let S:=badScatter P n D
  let Q:=sample P n
  let e:=E.indicator (fun _=>(1:ℝ))
  let g:=F.indicator (fun _=>(1:ℝ))
  let y:=S.indicator (fun _=>(1:ℝ))
  let l:=profileCost w χ d₀ a (inside w χ d₀ f)
  let u:=profileCost w χ d₀ a (outside w χ d₀ f)
  let v:=compensated w χ d₀ a
  let δ:=T/(n:ℝ)^2
  have em:MeasurableSet E:=two_run_measurable _ _ _ ap au
  have gm:MeasurableSet F:=measurableSet_le raw_rank_measurable fm
  have sm:MeasurableSet S:=(protected_meas P n D).of_compl
  have ei:Integrable e Q:=(integrable_const _).indicator em
  have gi:Integrable g Q:=(integrable_const _).indicator gm
  have yi:Integrable y Q:=(integrable_const _).indicator sm
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  have bound(x:Rows n p):l x≤v x-(e x-g x)+δ+y x ∧ v x-(e x-g x)≤u x+δ+y x:=by
    have h:f x∈Icc (η/2) (1-η/2):=by constructor <;> linarith [(fc x).1,(fc x).2]
    obtain ⟨clip,hit,_⟩:=ready le d₀ near (f x) h w q.wc q.bd
    have test:=test_faces q tn (show 0<f x by linarith [h.1]) (by linarith [h.2])
      dp hd clip hit x
    have ge:({z:Rows n p|rawRank z≤f x}:Set _).indicator (fun _=>(1:ℝ)) x=g x:=by
      by_cases z:rawRank x≤f x <;>simp [g,F,indicator,z]
    dsimp only at test
    rw [ge] at test
    change inside w χ d₀ f x ≤ g x+δ+y x ∧ g x≤outside w χ d₀ f x+δ+y x at test
    have ve:v x=e x-faceTrial w χ d₀ a x+globalMark w χ d₀ a x*trialDerivative w χ d₀ a x:=rfl
    rw [ve]
    unfold l u profileCost
    constructor <;>linarith only [test.1,test.2]
  have i:Integrable (fun x=>v x-(e x-g x)) Q:=ci.sub (ei.sub gi)
  have jl:Integrable l Q:=low.1
  have ju:Integrable u Q:=high.1
  have lq: -J≤∫x,l x ∂Q:=low.2
  have uq:(∫x,u x ∂Q)≤J:=high.2
  have lo:(∫x,l x ∂Q)≤∫x,v x-(e x-g x)+δ+y x ∂Q:=
    integral_mono jl ((i.add (integrable_const δ)).add yi) (fun x=>(bound x).1)
  have hi:(∫x,v x-(e x-g x) ∂Q)≤∫x,u x+δ+y x ∂Q:=
    integral_mono i ((ju.add (integrable_const δ)).add yi) (fun x=>(bound x).2)
  have ee:(∫x,e x ∂Q)=Q.real E:=integral_indicator_one em
  have gg:(∫x,g x ∂Q)=Q.real F:=integral_indicator_one gm
  have yy:(∫x,y x ∂Q)=Q.real S:=integral_indicator_one sm
  have vi:Integrable v Q:=ci
  have ii:Integrable (fun x=>v x-(e x-g x)+δ) Q:=i.add (integrable_const δ)
  have uu:Integrable (fun x=>u x+δ) Q:=ju.add (integrable_const δ)
  have si:Integrable (fun x=>e x-g x) Q:=ei.sub gi
  rw [integral_add ii yi,integral_add i (integrable_const δ),
    integral_const,measureReal_univ_eq_one,one_smul,yy] at lo
  rw [integral_add uu yi,integral_add ju (integrable_const δ),
    integral_const,measureReal_univ_eq_one,one_smul,yy] at hi
  rw [integral_sub vi si,integral_sub ei gi,ee,gg] at lo hi
  change |(∫x,v x ∂Q)-(Q.real E-Q.real F)|≤J+δ+Q.real S
  rw [abs_le];constructor <;>linarith only [lo,hi,lq,uq]

#print axioms signed_bracket

end SelfNormalized.TwoRunBounds.Pop
end
