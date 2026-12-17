import SelfNormalized.Section817MotionCF
import SelfNormalized.Section815RangeConc
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section813
open SelfNormalized.Specification (projectedGap)
variable {α:Type*} [MeasurableSpace α] {p k m:ℕ}
variable {P:ProbabilityMeasure (Vec p)} {L b ρ:ℝ}

def cushion (ρ:ℝ):=(1-ρ)/2
def contraction (b ρ:ℝ) := min (cushion ρ) ((1-(ρ+cushion ρ)^2)/(8*b^2))

theorem contraction_pos (bp:0<b) (rn:0≤ρ) (ru:ρ<1) : 0<contraction b ρ := by
  have q:0<cushion ρ:=by unfold cushion;linarith
  have r:ρ+cushion ρ<1:=by unfold cushion;linarith
  exact lt_min q (div_pos (by nlinarith) (by positivity))

theorem contraction_bound (ν:Measure ℝ) [IsProbabilityMeasure ν] {d:ℝ}
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (dp:0<d)
    (band:∀r:ℝ,b≤|r| *d → |r|≤1 ∨ |r| *d≤2*b → ‖chf ν r‖≤ρ+cushion ρ) :
    ‖chf ν 1‖≤1-contraction b ρ*min 1 (d^2) := by
  have c:0<cushion ρ:=by unfold cushion;linarith
  have r:ρ+cushion ρ<1:=by unfold cushion;linarith
  have cp:=contraction_pos bp rn ru
  by_cases l:b≤d
  · have h:=band 1 (by simpa) (Or.inl (by simp))
    have s:contraction b ρ*min 1 (d^2)≤cushion ρ:=
      (mul_le_of_le_one_right cp.le (min_le_left ..)).trans (min_le_left ..)
    unfold cushion at h s;linarith
  · have sm:=small_from_cramer_range ν (div_pos bp dp) (add_nonneg rn c.le) r
      (fun y hy hz=>band y ((div_le_iff₀ dp).mp hy) (Or.inr ((le_div_iff₀ dp).mp
        (by rw [mul_div_assoc];exact hz)))) (s:=1)
      (by rw [abs_one,one_le_div dp];exact le_of_not_ge l)
    rw [one_pow,mul_one,div_pow] at sm
    refine sm.trans (sub_le_sub_left ?_ _)
    refine (mul_le_mul (show contraction b ρ≤(1-(ρ+cushion ρ)^2)/(8*b^2) from min_le_right ..)
      (min_le_right 1 (d^2)) (by positivity) (by nlinarith [cp, show contraction b ρ≤
      (1-(ρ+cushion ρ)^2)/(8*b^2) from min_le_right ..])).trans_eq ?_
    field_simp

theorem score_abs {Q:ProbabilityMeasure α} {h:α→ℝ} (sc:Score Q h L) :
    (∫y,|h y| ∂(Q:Measure α)) ≤ 1+L:=by
  have e:=integral_mono sc.int.abs ((integrable_const 1).add sc.second.int)
    (show (fun y=>|h y|) ≤ (fun _=>1)+(fun y=>h y^2) from fun y=>by
      simp only [Pi.add_apply];nlinarith [sq_abs (h y),sq_nonneg (|h y|-1/2)])
  erw [integral_add (integrable_const 1) sc.second.int] at e
  simpa using e.trans (add_le_add le_rfl sc.second.est)

/-- A band of original-law frequencies is enough to control every
low frequency of the moved linearized statistic. -/
theorem gap_shift {Q:ProbabilityMeasure α} {h f:α→ℝ} (sc:Score Q h L)
    (fm:Measurable f) {d a:ℝ} (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (dp:0<d)
    (cr:∀r:ℝ,b≤|r| *d → ‖chf ((Q:Measure α).map f) r‖≤ρ)
    (lo:2*b*(|a| *(1+L))≤cushion ρ*d) (hi:|a| *(1+L)≤cushion ρ):
    ‖chf ((Q:Measure α).map (fun y=>f y+a*h y)) 1‖ ≤
      1-contraction b ρ*min 1 (d^2) := by
  let g:=fun y=>f y+a*h y
  have gm:Measurable g:=fm.add (sc.meas.const_mul a)
  haveI:IsProbabilityMeasure ((Q:Measure α).map g):=isProbabilityMeasure_map gm.aemeasurable
  apply contraction_bound _ bp rn ru dp
  intro r br hr
  have sub: (fun y=>g y-f y)=fun y=>a*h y:=by funext y;unfold g;ring
  have si:Integrable (fun y=>g y-f y) (Q:Measure α):=by rw [sub];exact sc.int.const_mul _
  have e:=chf_map_perturb (Q:Measure α) gm fm si r
  simp_rw [show ∀y,g y-f y=a*h y from fun y=>congrFun sub y] at e
  simp_rw [abs_mul] at e
  rw [integral_const_mul] at e
  refine (norm_le_insert' _ _).trans (add_le_add (cr r br) (e.trans ?_))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (score_abs sc)
    (abs_nonneg _)) (abs_nonneg _)).trans ?_
  have lp:0≤|a| *(1+L):=mul_nonneg (abs_nonneg _) ((integral_nonneg
    (fun _=>abs_nonneg _)).trans (score_abs sc))
  rcases hr with v|v
  · exact (mul_le_of_le_one_left lp v).trans hi
  · apply le_of_mul_le_mul_right _ dp
    exact (show _=|r| *d*(|a| *(1+L)) by ring).le.trans ((mul_le_mul_of_nonneg_right v lp).trans lo)

end OrdinaryWildThreeHalves.EvenFit.Motion
