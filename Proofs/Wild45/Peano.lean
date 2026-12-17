import Wild45.Levels
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/-- Joint Peano remainder. The base point may move with the increment. -/
def Peano (k : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Tendsto (fun z : ℝ × ℝ => f z.1 z.2 / z.2^k) (𝓝 (t,0)) (𝓝 0)

theorem peano0 {f : ℝ → ℝ} (c : Continuous f) :
    Peano 0 (fun t x => f (t+x)-f t) := by
  intro t
  simp only [pow_zero,div_one]
  have d : Continuous (fun p : ℝ × ℝ => f (p.1+p.2)-f p.1) := by fun_prop
  simpa using d.tendsto (t,0)

theorem peano_step {f g : ℝ → ℝ → ℝ}
    (z : ∀ t, f t 0 = 0) (df : ∀ t x, HasDerivAt (f t) (g t x) x) (gh : Peano n g) :
    Peano (n+1) f := by
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨d,dp,hd⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp (gh t) _ ep)
  filter_upwards [Metric.ball_mem_nhds (t,(0:ℝ)) dp] with p hp
  rcases p with ⟨v,y⟩
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hp
  simp only [Real.dist_eq,sub_zero]
  by_cases ye : y=0
  · simpa [ye,z] using ep
  have cf := continuous_iff_continuousAt.mpr (fun u => (df v u).continuousAt)
  have ex : ∃ w, |w| ≤ |y| ∧ w ≠ 0 ∧ f v y = y * g v w := by
    rcases lt_or_gt_of_ne ye with h|h
    · obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope (f v) (g v) h cf.continuousOn
        (fun a _ => df v a)
      rw [z,zero_sub,zero_sub,neg_div_neg_eq] at e
      refine ⟨w, ?_,hw.2.ne,?_⟩
      · rw [abs_of_neg hw.2,abs_of_neg h]; linarith [hw.1]
      · rw [e,mul_div_cancel₀ _ ye]
    · obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope (f v) (g v) h cf.continuousOn
        (fun a _ => df v a)
      rw [z,sub_zero,sub_zero] at e
      refine ⟨w, ?_,hw.1.ne',?_⟩
      · rw [abs_of_pos hw.1,abs_of_pos h]; exact hw.2.le
      · rw [e,mul_div_cancel₀ _ ye]
  obtain ⟨w,hw,w0,e⟩ := ex
  have he := hd (a:=(v,w)) (by
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hp.1,hw.trans_lt hp.2⟩)
  change dist (g v w / w^n) 0 < ε at he
  rw [Real.dist_eq,sub_zero,abs_div,abs_pow] at he
  rw [e,pow_succ,mul_comm (y^n),mul_div_mul_left _ _ ye,abs_div,abs_pow]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ (abs_nonneg _) hw n)).trans_lt he


end Wild45
