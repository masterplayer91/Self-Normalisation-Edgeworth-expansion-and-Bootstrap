import SelfNormalized.Section822Guard
import SelfNormalized.Section822Explicit
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

theorem draw_probability (P:ProbabilityMeasure (Vec p)) (n:ℕ) {E:Set (ℝ × Rows n p)}
    (me:MeasurableSet E) :
    (draw P n).real E = ((sample P n).real {x|(1,x)∈E}+
      (sample P n).real {x|(-1,x)∈E})/2 := by
  have f (w:ℝ):signedRows P n w E=sample P n {x|(w,x)∈E}:=
    Measure.map_apply (by fun_prop) me
  have u:=measure_ne_top (signedRows P n 1) E
  have v:=measure_ne_top (signedRows P n (-1)) E
  rw [Measure.real,draw,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,bothRows,Measure.add_apply,ENNReal.toReal_add u v,f,f]
  unfold Measure.real;ring

def hitSet (n:ℕ) (J:Fin k↪Fin p) (h:Vec p→ℝ) (H T s ε:ℝ) :=
  {x:Rows n p|x∈retainAll n J h H T ∧ motion h x≤s/2 ∧ ∀j,s<trial J s (motion h) (ε,x) j}

def stable (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (H T s:ℝ) :=
  ((sample P n).real (hitSet n J h H T s 1) +
    (sample P n).real (hitSet n J h H T s (-1)))/2

theorem stable_compare (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (hm:Measurable h) (H T s:ℝ) :
    |stable n P J h H T s-original n P J h H T s| ≤
      (sample P n).real (exceptional n h T s) := by
  let E:=retainedSet n J h H T ∩ {z:ℝ × Rows n p|∀j,s<trial J s (motion h) z j}
  have me:MeasurableSet E:=by
    unfold E
    apply MeasurableSet.inter (measurable_snd (retain_meas n J hm H T))
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp (trial_meas J s (motion_meas n hm)))
  let q:=fun a:ℝ=>(sample P n).real (hitSet n J h H T s a)
  let r:=fun a:ℝ=>(sample P n).real {x|(a,x)∈E}
  let e:=(sample P n).real (exceptional n h T s)
  have le (a:ℝ):q a≤r a ∧ r a≤q a+e:= by
    constructor
    · exact measureReal_mono (fun x hx=>⟨hx.1,hx.2.2⟩)
    · apply le_trans _ (measureReal_union_le ..)
      refine measureReal_mono ?_
      intro x hx
      rcases le_or_gt (motion h x) (s/2) with h0|h0
      · exact Or.inl ⟨hx.1,h0,hx.2⟩
      · have g:x∈retainAll n J h H T:=hx.1
        exact Or.inr ⟨fun i=>(g i).1,h0⟩
  unfold original
  rw [draw_probability P n me]
  change |(q 1+q (-1))/2-(r 1+r (-1))/2|≤e
  obtain ⟨p,q1⟩:=le 1
  obtain ⟨t,u⟩:=le (-1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
