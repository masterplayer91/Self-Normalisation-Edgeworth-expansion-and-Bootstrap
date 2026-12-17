import SelfNormalized.Section829BoxPair
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000

variable {ι:Type*} {q r H δ:ℝ} {K:ι→ℝ} {a b c:ι→ℂ}

theorem BoxPair.prod (qn:0≤q) (rn:0≤r)
    (all:∀i,BoxPair (K i) q r (a i) (b i)) (s:Finset ι):
    BoxPair (∏i∈s,4*K i) q r (∏i∈s,a i) (∏i∈s,b i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.prod_empty] using BoxPair.one qn rn
  | @insert i s hi ih=>
    simp only [Finset.prod_insert hi]
    exact (all i).mul ih qn rn

theorem BoxTriple.prod (qn:0≤q) (dp:0<δ)
    (all:∀i,BoxTriple (K i) q H δ (a i) (b i) (c i)) (s:Finset ι):
    BoxTriple (∏i∈s,4*K i) q H δ (∏i∈s,a i) (∏i∈s,b i) (∏i∈s,c i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.prod_empty] using BoxTriple.one (H:=H) qn dp.le
  | @insert i s hi ih=>
    simp only [Finset.prod_insert hi]
    exact (all i).mul ih qn dp

end SelfNormalized.TwoRunBounds.Pop
end
