import Wild45.Curve
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

def dd (f g : ℝ → ℝ) (s t : ℝ) := if s = t then g t else (f s-f t)/(s-t)

theorem dd_eq (f g : ℝ → ℝ) (s t : ℝ) : f s - f t = dd f g s t * (s-t) := by
  by_cases h : s = t
  · simp [h]
  · simp [dd,h,sub_ne_zero.mpr h]

theorem dd_cont {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => dd f g p.1 p.2) := by
  have cf := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  by_cases st : s=t
  · subst s
    apply Metric.continuousAt_iff.mpr
    intro ε ep
    obtain ⟨d,dp,h⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x:=t)) ε ep
    refine ⟨d,dp,?_⟩
    rintro ⟨x,y⟩ hv
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hv
    change dist (dd f g x y) (dd f g t t) < ε
    rw [show dd f g t t = g t by simp [dd]]
    obtain l|e|l := lt_trichotomy x y
    · obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope f g l cf.continuousOn (fun a _ => df a)
      have eq : dd f g x y = g z := by rw [dd,if_neg l.ne,w,←neg_sub x y,←neg_sub (f x) (f y),neg_div_neg_eq]
      rw [eq]; apply h;rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1,hz.2]
    · subst x;rw [dd,if_pos rfl];apply h;rw [Real.dist_eq,abs_lt];exact hv.2
    · obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope f g l cf.continuousOn (fun a _ => df a)
      rw [dd,if_neg l.ne',←w]; apply h;rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1,hz.2]
  · have c : ContinuousAt (fun p : ℝ × ℝ => (f p.1-f p.2)/(p.1-p.2)) (s,t) :=
      ((cf.comp continuous_fst).sub (cf.comp continuous_snd)).continuousAt.div
        (continuous_fst.sub continuous_snd).continuousAt (sub_ne_zero.mpr st)
    apply c.congr
    filter_upwards [(continuous_fst.sub continuous_snd).continuousAt.eventually_ne
      (show (s,t).1 - (s,t).2 ≠ 0 from sub_ne_zero.mpr st)] with p hp
    exact (if_neg (sub_ne_zero.mp hp)).symm

theorem dd_ne {f g : ℝ → ℝ} (m : StrictMono f) (p : ∀ t, 0 < g t) (s t : ℝ) :
    dd f g s t ≠ 0 := by
  unfold dd
  split
  · exact (p _).ne'
  · rename_i h
    exact div_ne_zero (sub_ne_zero.mpr (m.injective.ne h)) (sub_ne_zero.mpr h)

end Wild45
