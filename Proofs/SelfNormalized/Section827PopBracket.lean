import SelfNormalized.Section827PopFaces
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl spectralBounds)

instance instSample (P:RowLaw p) (n:ℕ):IsProbabilityMeasure (sample P n):=
  Measure.pi.instIsProbabilityMeasure _

variable [NeZero p] {T D C H B η:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

def lowerPrediction (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (t:ℝ):ℝ:=prediction P n (center d₀) (lower w χ d₀ t)
def upperPrediction (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (t:ℝ):ℝ:=prediction P n (center d₀) (upper w χ d₀ t)
def cdf (P:RowLaw p) (n:ℕ) (t:ℝ):ℝ:=(sample P n).real {x|rawRank x≤t}

def Enclosure (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (η C:ℝ):Prop:=∀t∈Icc η (1-η),
  lowerPrediction P w χ d₀ t-C/(n:ℝ)^2 ≤ cdf P n t ∧
  cdf P n t ≤ upperPrediction P w χ d₀ t+C/(n:ℝ)^2

theorem good_bracket [NeZero n] (q:KernelLaw n T w K) (tn:0≤T)
    (dp:0<D) (hd:d₀∉badScatter P n D) (ep:0<η)
    (ready:ChartReady η D H (correl P) χ) (small:1/(n:ℝ)^2≤η/(16*(p:ℝ)))
    (tr:TrialControl P n (scatterOrder p) C H)
    (close:(sample P n).real (badScatter P n D) ≤ B/(n:ℝ)^2):
    Enclosure P w χ d₀ η (T+C+B):=by
  intro t ht
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  obtain ⟨clip,hit,lo,hi⟩:=ready small d₀ near t ht w q.wc q.bd
  obtain ⟨li,ll⟩:=tr (center d₀) _ lo
  obtain ⟨ui,uu⟩:=tr (center d₀) _ hi
  have em:MeasurableSet {x:Rows n p|rawRank x≤t}:=measurableSet_le raw_rank_measurable measurable_const
  have test:=test_faces q tn (ep.trans_le ht.1) (by linarith [ht.2]) dp hd clip hit
  obtain ⟨l,u⟩:=trial_squeeze (S:=badScatter P n D) (δ:=T/(n:ℝ)^2) em li ui ll uu test
  have e:T/(n:ℝ)^2+C/(n:ℝ)^2+(sample P n).real (badScatter P n D)≤(T+C+B)/(n:ℝ)^2:=by
    rw [add_div,add_div];exact add_le_add le_rfl close
  exact ⟨(sub_le_sub_left e _).trans l,u.trans (add_le_add le_rfl e)⟩

theorem small_bracket (P:RowLaw p) (χ:ScatterSpace p→ℝ) (n:ℕ) (hb:1≤B/(n:ℝ)^2):
    Enclosure P (fun _=>0) χ (0:Rows n p) η B:=by
  intro t _
  have z₁:lowerPrediction P (fun _=>0) χ (0:Rows n p) t=0:=by
    simp [lowerPrediction,prediction,translate,lower,scatterWeight,scatterTransform,boxProfile]
  have z₂:upperPrediction P (fun _=>0) χ (0:Rows n p) t=0:=by
    simp [upperPrediction,prediction,translate,upper,scatterWeight,scatterTransform,boxProfile]
  rw [z₁,z₂,zero_add]
  exact ⟨(by linarith:0-B/(n:ℝ)^2≤0).trans measureReal_nonneg,measureReal_le_one.trans hb⟩

#print axioms good_bracket
#print axioms small_bracket
end SelfNormalized.TwoRunBounds.Pop
end
