import Wild45.LinearLaw
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem cdf_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] (t d : ℝ)
    {h : ℝ} (hp : 0 < h) :
    avgΦ μ (t-d) h ≤ μ.real (Set.Iic t) + (1 - Φ (h*d)) ∧
    μ.real (Set.Iic t) ≤ avgΦ μ (t+d) h + (1 - Φ (h*d)) := by
  let I := (Set.Iic t).indicator (fun _ => (1:ℝ))
  have m : Integrable I μ := (integrable_const _).indicator measurableSet_Iic
  have r : (∫ z, I z ∂μ) = μ.real (Set.Iic t) := by
    unfold I;rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
  have j (a : ℝ) : Integrable (fun z => Φ (h*(a-z))) μ := intΦ (by fun_prop)
  have pn := (phi01 (h*d)).2
  unfold avgΦ
  rw [←r]
  constructor
  · have h0 : (fun z => Φ (h*(t-d-z))) ≤ (fun z => I z + (1-Φ (h*d))) := by
      intro z
      by_cases l : z ≤ t
      · simp only [I,Set.indicator_of_mem (show z ∈ Set.Iic t from l)]
        linarith [(phi01 (h*(t-d-z))).2]
      · simp only [I,Set.indicator_of_not_mem (show z ∉ Set.Iic t from l),zero_add]
        have b := normal_strict.monotone (show h*(t-d-z) ≤ -(h*d) by nlinarith)
        linarith [refl_phi (h*d)]
    have e := integral_mono (j (t-d)) (m.add (integrable_const _)) h0
    simp only [Pi.add_apply] at e
    rw [integral_add m (integrable_const _)] at e
    simpa using e
  · have h0 : I ≤ (fun z => Φ (h*(t+d-z)) + (1-Φ (h*d))) := by
      intro z
      by_cases l : z ≤ t
      · simp only [I,Set.indicator_of_mem (show z ∈ Set.Iic t from l)]
        linarith [normal_strict.monotone (show h*d ≤ h*(t+d-z) by nlinarith)]
      · simp only [I,Set.indicator_of_not_mem (show z ∉ Set.Iic t from l)]
        linarith [(phi01 (h*(t+d-z))).1]
    have e := integral_mono m ((j (t+d)).add (integrable_const _)) h0
    simp only [Pi.add_apply] at e
    rw [integral_add (j _) (integrable_const _)] at e
    simpa using e

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem unsmooth (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (cmp : ∀ a h, Tendsto (fun i => avgΦ (μ i) a h) l (𝓝 (avgΦ N01 a h))) (t : ℝ) :
    Tendsto (fun i => (μ i).real (Set.Iic t)) l (𝓝 (Φ t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have e4 : 0 < ε/4 := by positivity
  obtain ⟨d,dp,bd⟩ := Metric.continuousAt_iff.mp (phi_cont.continuousAt (x:=t)) _ e4
  let w := d/4
  have wp : 0 < w := by unfold w;positivity
  have h : Tendsto Φ atTop (𝓝 1) := by
    have s := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop N01)
    simpa [Φ,N01,Function.comp_def] using s
  obtain ⟨h,hp,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h.comp (tendsto_id.atTop_mul_const wp)).eventually (lt_mem_nhds
      (show 1-ε/4 < 1 by linarith)))).exists
  change 1-ε/4 < Φ (h*w) at hb
  have b₁ := bd (x:=t-w-w) (by rw [Real.dist_eq,abs_lt];unfold w;constructor <;>linarith)
  have b₂ := bd (x:=t+w+w) (by rw [Real.dist_eq,abs_lt];unfold w;constructor <;>linarith)
  have c₁ := (cdf_sandwich N01 (t-w-w) w hp).2
  have c₂ := (cdf_sandwich N01 (t+w+w) w hp).1
  rw [sub_add_cancel] at c₁
  rw [add_sub_cancel_right] at c₂
  change Φ (t-w-w) ≤ _ at c₁
  change _ ≤ Φ (t+w+w) + _ at c₂
  filter_upwards [Metric.tendsto_nhds.mp (cmp (t-w) h) _ e4,
    Metric.tendsto_nhds.mp (cmp (t+w) h) _ e4] with i x y
  have z := cdf_sandwich (μ i) t w hp
  simp only [Real.dist_eq,abs_lt] at b₁ b₂ x y ⊢
  constructor <;> linarith

theorem weighted_clt (m : Weight ν) {k : ι → ℕ} (a : ∀ i, Fin (k i) → ℝ)
    (v : Tendsto (fun i => varianceSum (a i)) l (𝓝 1))
    (d : Tendsto (fun i => thirdSum (a i)) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => (sample ν (k i)).real {w | dot (a i) w ≤ t}) l (𝓝 (Φ t)) := by
  have mm (i : ι) : Measurable (dot (a i)) := by unfold dot;fun_prop
  letI (i : ι) : IsProbabilityMeasure ((sample ν (k i)).map (dot (a i))) :=
    isProbabilityMeasure_map (mm i).aemeasurable
  have j := unsmooth (fun i => (sample ν (k i)).map (dot (a i))) (smooth_limit m a v d) t
  exact j.congr (fun i => map_measureReal_apply (mm i) measurableSet_Iic)

end Wild45
