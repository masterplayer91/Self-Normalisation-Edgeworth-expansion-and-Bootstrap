import SelfNormalized.Section818Fractional
import SelfNormalized.Section818SliceBound
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1500000
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t d : ℝ}

def sliceWeight (a d t:ℝ) (x:Ω):=
   (if 2*t≤d then fill μ f (a+2*t) x else 1) - fill μ f (a+t) x

theorem slice_mass (fm:Measurable f) (low:∀x,-1≤f x) (high:∀x,f x≤1)
    (an:0≤a) (ad:a+d≤1) (tp:0<t) (tu:t≤d):
    let w:=sliceWeight μ f a d t
    Integrable w μ ∧ (∀x,0≤w x) ∧ (∀x,w x≠0→ rankCut μ f (a+t)≤f x) ∧
    (∫x,w x ∂μ)=(if 2*t≤d then t else 1-(a+t)):=by
  intro w
  have bp:0<a+t:=by positivity
  have bu:a+t≤1:=by linarith
  have g:=fill_mem μ f fm low high bp bu
  have h:=fill_mean μ f fm low high bp bu
  have i:=fill_int μ f fm (a+t)
  by_cases step:2*t≤d
  · have cu:a+2*t≤1:=by linarith
    have m:=fill_mono μ f fm low high bp cu (by linarith : a+t ≤ a+2*t)
    have e:w=fun x=>fill μ f (a+2*t) x-fill μ f (a+t) x:=by
      funext x;unfold w sliceWeight;rw [if_pos step]
    rw [e,if_pos step]
    have h' := fill_mean μ f fm low high (by positivity:0<a+2*t) cu
    have i':=fill_int μ f fm (a+2*t)
    refine ⟨i'.sub i,fun x=>sub_nonneg.mpr (m x),?_,?_⟩
    · intro x hx;apply le_of_not_gt;intro lt
      have eq:=fill_below μ f x lt
      have q:=le_antisymm (fill_mem μ f fm low high (by positivity:0<a+2*t) cu x).2
        (eq.ge.trans (m x))
      exact hx (sub_eq_zero.mpr (q.trans eq.symm))
    · rw [integral_sub i' i,h,h']; ring
  · have e:w=fun x=>1-fill μ f (a+t) x:=by
      funext x;unfold w sliceWeight;rw [if_neg step]
    rw [e,if_neg step]
    refine ⟨(integrable_const _).sub i,fun x=>sub_nonneg.mpr (g x).2,
      fun x hx=>le_of_not_gt fun lt=>hx (sub_eq_zero.mpr (fill_below μ f x lt).symm),?_⟩
    rw [integral_sub (integrable_const _) i,h,integral_const,measureReal_univ_eq_one,one_smul]

def slices (E:Set Ω) (a r L d:ℝ):Prop:=
  ∀t:ℝ,(∃k:ℕ,t=(2:ℝ)^k*r)→t≤d→atCut μ ξ f G E (sliceWeight μ f a d t) a r L t

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
