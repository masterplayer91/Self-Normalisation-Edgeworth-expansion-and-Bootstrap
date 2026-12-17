import SelfNormalized.Section829MomentExtend

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

def liftExp (p i:ℕ):ℕ:=(1+i+i)+(1+i)*Module.finrank ℝ (Moments p)+1
def liftStart (p:ℕ):ℝ:=2+3*extensionLoss+ballSize p
omit [NeZero p] [NeZero n] in
theorem SampleLip.full {g:Rows n p→ℂ} (h:SampleLip g ((n:ℝ)^i))
    (large:liftStart p≤n):
    ∃G:Moments p→ℂ, (∀x,G (nonlin x)=g x) ∧ Measurable G ∧ Integrable G volume ∧
      (∀v,‖G v‖≤(n:ℝ)^liftExp p i) ∧
      (∀v u,‖G v-G u‖≤(n:ℝ)^liftExp p i*‖v-u‖) ∧
      (∫v,‖G v‖)≤(n:ℝ)^liftExp p i:=by
  have v0:0≤ballSize p:=measureReal_nonneg
  have e0:=ext_pos
  unfold liftStart at large
  have nn:1≤(n:ℝ):=by linarith
  have bn:1≤(n:ℝ)^i:=one_le_pow₀ nn
  obtain ⟨G,e,off,lip,bd⟩:=h.extend bn
  have c:Continuous G:=(LipschitzWith.of_dist_le_mul
    (K:=⟨extensionLoss*(n:ℝ)^i,by positivity⟩) (fun x y=>by
      simpa only [dist_eq_norm] using lip x y)).continuous
  have bnd:(n:ℝ)^i+extensionLoss*(n:ℝ)^i*(3*(n:ℝ)^i)≤(n:ℝ)^(1+i+i):=by
    rw [pow_add,pow_add,pow_one]
    have hh:1+3*extensionLoss≤n:=by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((n:ℝ)^i)),bn]
  have ll:extensionLoss*(n:ℝ)^i≤(n:ℝ)^(1+i+i):=by
    rw [pow_add,pow_add,pow_one]
    exact (mul_le_mul_of_nonneg_right (by linarith:extensionLoss≤(n:ℝ)) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) bn)
  have big:(n:ℝ)^(1+i+i)≤(n:ℝ)^liftExp p i:=
    pow_le_pow_right₀ nn (by unfold liftExp;omega)
  let S:=Metric.closedBall (0:Moments p) ((n:ℝ)^(1+i))
  have sm:MeasurableSet S:=Metric.isClosed_closedBall.measurableSet
  have ig:Integrable (S.indicator (fun _=>(n:ℝ)^(1+i+i))) volume:=
    (integrable_indicator_iff sm).mpr (integrableOn_const.mpr
      (Or.inr (isCompact_closedBall _ _).measure_lt_top))
  have z(v):‖G v‖≤S.indicator (fun _=>(n:ℝ)^(1+i+i)) v:=by
    by_cases a:v∈S
    · rw [indicator_of_mem a];exact (bd v).trans bnd
    have l:(n:ℝ)^(1+i)<‖v‖:=by simpa [S,Metric.mem_closedBall] using a
    rw [pow_add,pow_one] at l
    have j:2*(n:ℝ)^i<‖v‖:=(mul_le_mul_of_nonneg_right (by linarith:2≤(n:ℝ))
      (by positivity)).trans_lt l
    rw [indicator_of_not_mem a,off v j,norm_zero]
  have gi:Integrable G volume:=ig.mono' c.aestronglyMeasurable (ae_of_all _ z)
  refine ⟨G,e,c.measurable,gi,fun v=>(bd v).trans (bnd.trans big),
    fun v u=>(lip v u).trans (mul_le_mul_of_nonneg_right (ll.trans big) (norm_nonneg _)),?_⟩
  refine (integral_mono gi.norm ig z).trans ?_
  rw [integral_indicator sm,setIntegral_const,smul_eq_mul]
  unfold S liftExp
  rw [Measure.addHaar_real_closedBall' volume _ (by positivity),pow_add _ _ 1,pow_one,
      pow_add _ (1+i+i),pow_mul]
  have vl:ballSize p≤(n:ℝ):=by linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vl (by positivity:
    0≤((n:ℝ)^(1+i))^Module.finrank ℝ (Moments p))) (by positivity:
    0≤(n:ℝ)^(1+i+i))).trans_eq (by ring)
#print axioms SampleLip.full

end SelfNormalized.TwoRunBounds.Pop
end
