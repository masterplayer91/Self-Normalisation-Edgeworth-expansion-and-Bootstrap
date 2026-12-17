import SelfNormalized.Section822OneCapped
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
variable {η:ℝ}


variable [NeZero p]
def baseOuter4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=
  fullCDF P A x (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x))

def baseInner4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  noiseCDF P A x w (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))

def adaptiveGap4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):=
  baseInner4 P A s L x w-baseOuter4 P A s L x

theorem adaptive_gap_eq4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n):
    let t:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x)
    let q:=cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    adaptiveGap4 P A s L x w=
     (fullCDF P A x q-fullCDF P A x t)+
      (randomBase P A (resample x w) q-randomBase P A x q)+
      (∑i,(w i^2-1)*gramResponse n P A q (outer (x i)))/(n:ℝ):=by
  intro t q
  change noiseCDF P A x w q-fullCDF P A x t=_
  rw [←noise_response,noise_split,full_split P A x q,map_add]
  ring

theorem certain_iff4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∈certain4 P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score x ∧ OrdinaryWildThreeHalves.score (resample x w)≤topRadius n p L ∧
    W (x,w)<baseOuter4 P A s L x ∧ W (x,w)<1 ∧ baseInner4 P A s L x w + W (x,w)<1 ∧
    adaptiveGap4 P A s L x w < -W (x,w):=by
  have eq:adaptiveGap4 P A s L x w < -W (x,w) ↔
      baseInner4 P A s L x w + W (x,w) < baseOuter4 P A s L x:=by
    unfold adaptiveGap4;constructor <;> intro h <;> linarith
  rw [eq]
  exact rank_order wn

theorem excluded_iff4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) (W:Rows n p×Vec n→ℝ) (wn:0≤W (x,w)):
    w∉possible4 P A s L W x ↔
    s≤OrdinaryWildThreeHalves.score (resample x w) ∧ OrdinaryWildThreeHalves.score x≤topRadius n p L ∧
    W (x,w)<baseInner4 P A s L x w ∧ W (x,w)<1 ∧ baseOuter4 P A s L x + W (x,w)<1 ∧
    W (x,w)<adaptiveGap4 P A s L x w:=by
  have eq:W (x,w)<adaptiveGap4 P A s L x w ↔
      baseOuter4 P A s L x + W (x,w) < baseInner4 P A s L x w:=by
    unfold adaptiveGap4;constructor <;> intro h <;> linarith
  simp only [possible4,Set.mem_setOf_eq,not_le,eq]
  exact rank_order wn

end OrdinaryWildThreeHalves.EvenFit.One
