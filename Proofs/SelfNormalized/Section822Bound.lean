import SelfNormalized.Section822Pair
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

variable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
variable {z d:α→ℂ} {E:Set α} {c V B T:ℝ}

def fw (E:Set α) (z d:α→ℂ) := E.indicator (fun x=>Complex.exp (z x-d x))

def cap (E:Set α) (z d:α→ℂ) (c:ℝ):Prop := ∀x∈E, (z x-d x).re≤c

theorem fw_le (hc:cap E z d c) (x:α) : ‖fw E z d x‖≤exp c := by
  unfold fw
  by_cases t:x∈E
  · rw [Set.indicator_of_mem t,Complex.norm_exp]; exact exp_le_exp.mpr (hc x t)
  · rw [Set.indicator_of_not_mem t,norm_zero];exact exp_nonneg _

theorem fw_int (hc:cap E z d c) (em:MeasurableSet E) (zm:Measurable z) (dm:Measurable d) :
    Integrable (fw E z d) μ :=
  (integrable_const (exp c)).mono' (((zm.sub dm).cexp).indicator em).aestronglyMeasurable
    (ae_of_all _ (fw_le hc))

def fee (c V B:ℝ) (i:ℕ) := cost c*(64*V^i+B)
theorem fee_nn (c:ℝ) (vn:0≤V) (bn:0≤B) (i:ℕ) : 0≤fee c V B i :=
  mul_nonneg (cost_nn c) (by positivity)

theorem bound (hc:cap E z d c) (hr:cap E (-z) d c)
    {w:α→ℝ} (bn:0≤B) (wn:∀x,0≤w x)
    (del:∀x∉E,1≤B*w x)
    (a:∀x,radius (z x) (d x)^4 ≤ 64*V^4*w x)
    (b:∀x,radius (z x) (d x)^3 ≤ 64*V^3*w x)
    (x:α) :
    let f:=fw E z d x
    let g:=fw E (-z) d x
    ‖even f g-(1+core (z x) (d x))‖ ≤ fee c V B 4 * w x ∧
    ‖odd f g-z x‖ ≤ fee c V B 3 * w x := by
  dsimp only [fw,fee,Pi.neg_apply]
  simp only [mul_assoc (cost c),add_mul]
  by_cases t:x∈E
  · simp only [Set.indicator_of_mem t,Pi.neg_apply]
    have r:=paired (hc x t) (hr x t)
    have q:=mul_nonneg bn (wn x)
    exact ⟨r.1.trans (mul_le_mul_of_nonneg_left ((a x).trans (le_add_of_nonneg_right q))
      (cost_nn _)),r.2.trans (mul_le_mul_of_nonneg_left ((b x).trans
        (le_add_of_nonneg_right q)) (cost_nn _))⟩
  · simp only [Set.indicator_of_not_mem t]
    have r:=killed (z x) (d x) c
    exact ⟨r.1.trans (mul_le_mul_of_nonneg_left (add_le_add (a x) (del x t)) (cost_nn _)),
       r.2.trans (mul_le_mul_of_nonneg_left (add_le_add (b x) (del x t)) (cost_nn _))⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
