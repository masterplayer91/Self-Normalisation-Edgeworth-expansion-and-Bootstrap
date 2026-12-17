import SelfNormalized.Section821OneOrdering
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}


variable [NeZero p]
def baseOuter (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=
  affineRank n P A (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x)) (gramDiff P x)

def baseInner (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  affineRank n P A (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))
    (gramDiff P x+gramNoise id x w)

def adaptiveGap (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  baseInner P A s L x w-baseOuter P A s L x

theorem adaptive_gap_eq (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):
    let t:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x)
    let q:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    adaptiveGap P A s L x w=
     (affineRank n P A q (gramDiff P x)-affineRank n P A t (gramDiff P x))+
      (∑i,(w i^2-1)*gramResponse n P A q (outer (x i)))/(n:ℝ):=affine_difference P A _ _ x w

theorem certain_iff (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∈certain P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score x ∧ OrdinaryWildThreeHalves.score (resample x w)≤topRadius n p L ∧
    W (x,w)<baseOuter P A s L x ∧ W (x,w)<1 ∧ baseInner P A s L x w + W (x,w)<1 ∧
    adaptiveGap P A s L x w < -W (x,w):=by
  have eq:adaptiveGap P A s L x w < -W (x,w) ↔
      baseInner P A s L x w + W (x,w) < baseOuter P A s L x:=by
    unfold adaptiveGap;constructor <;> intro h <;> linarith
  rw [eq]
  exact rank_order wn

theorem excluded_iff (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∉possible P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score (resample x w) ∧ OrdinaryWildThreeHalves.score x≤topRadius n p L ∧
    W (x,w)<baseInner P A s L x w ∧ W (x,w)<1 ∧ baseOuter P A s L x + W (x,w)<1 ∧
    W (x,w)<adaptiveGap P A s L x w:=by
  have eq:W (x,w)<adaptiveGap P A s L x w ↔
      baseOuter P A s L x + W (x,w) < baseInner P A s L x w:=by
    unfold adaptiveGap;constructor <;> intro h <;> linarith
  simp only [possible,Set.mem_setOf_eq,not_le,eq]
  exact rank_order wn

end OrdinaryWildThreeHalves.EvenFit.One
