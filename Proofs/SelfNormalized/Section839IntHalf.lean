import SelfNormalized.Section839IntGap
import SelfNormalized.Section839IntRange
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open Section813
-- Adapted from Section815MovedCross and Section821MovedBand. Lift the
-- scalar interval to the row product and keep an explicit band endpoint.
theorem half_conc_of_range {α : Type*} [MeasurableSpace α] (Q : ProbabilityMeasure α)
    {z : α → ℝ} (zm : Measurable z) {b ρ S : ℝ} (hb : 0 < b) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h2b : 2 * b ≤ S)
    (hcr : ∀ s, b ≤ |s| → |s| ≤ S → ‖chf ((Q : Measure α).map z) s‖ ≤ ρ)
    {l N : ℕ} (hl : 0 < l) (hN : 0 < N) (c δ : ℝ) (hδ : 0 ≤ δ) :
    (sample Q l).real {y | |(∑ i, z (y i)) / √(N : ℝ) - c| ≤ δ} ≤
      48 / 43 * (√((N : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) * δ +
        48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) := by
  set μz := (Q : Measure α).map z
  haveI : IsProbabilityMeasure μz := isProbabilityMeasure_map zm.aemeasurable
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsl : 0 < √(l : ℝ) := Real.sqrt_pos.mpr hl'
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN'
  have hS : 0 < S := by linarith
  set c' := (1 - ρ ^ 2) / (8 * b ^ 2)
  have hc' : 0 < c' := by
    have : ρ ^ 2 < 1 := by nlinarith
    have : 0 < 1 - ρ ^ 2 := by linarith
    positivity
  set u₀ := 1 / (S * √(l : ℝ))
  have hu₀ : 0 < u₀ := by positivity
  set v := max (δ * (√(N : ℝ) / √(l : ℝ))) u₀
  have hv : 0 < v := lt_of_lt_of_le hu₀ (le_max_right _ _)
  have hsmall : ∀ s, |s| ≤ b → ‖chf μz s‖ ≤ 1 - c' * s ^ 2 := fun s hs =>
    small_from_cramer_range μz hb hρ0 hρ (fun s h1 h2 => hcr s h1 (h2.trans h2b)) hs
  have hlarge : ∀ s, b ≤ |s| → |s| ≤ 1 / (v * √(l : ℝ)) → ‖chf μz s‖ ≤ ρ := by
    intro s h1 h2
    refine hcr s h1 (h2.trans ?_)
    have : 1 / (v * √(l : ℝ)) ≤ 1 / (u₀ * √(l : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hsl.le)
    refine this.trans (le_of_eq ?_)
    have e : u₀ * √(l : ℝ) = 1 / S := by
      simp only [u₀]; rw [div_mul_eq_mul_div, one_mul, mul_comm S, ← div_div, div_self hsl.ne']
    rw [e, one_div_one_div]
  have key := sum_concentration_range μz hl hc' hρ0 hsmall hv hlarge (c * (√(N : ℝ) / √(l : ℝ)))
  have hmap := pi_map_coord (Q : Measure α) zm l
  have hSm : Measurable fun y : Fin l → ℝ => (∑ i, y i) / √(l : ℝ) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hset : MeasurableSet {y : Fin l → ℝ |
      |(∑ i, y i) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ))| ≤ v} :=
    measurableSet_le ((hSm.sub_const _).abs) measurable_const
  have hF : Measurable (fun x : Fin l → α => fun i => z (x i)) :=
    measurable_pi_lambda _ fun i => zm.comp (measurable_pi_apply i)
  rw [← hmap, map_measureReal_apply hF hset] at key
  have hsub : {y : Fin l → α | |(∑ i, z (y i)) / √(N : ℝ) - c| ≤ δ} ⊆
      (fun x : Fin l → α => fun i => z (x i)) ⁻¹'
        {y : Fin l → ℝ | |(∑ i, y i) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ))| ≤ v} := by
    intro y hy
    simp only [Set.mem_setOf_eq, Set.mem_preimage] at hy ⊢
    have e : (∑ i, z (y i)) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ)) =
        ((∑ i, z (y i)) / √(N : ℝ) - c) * (√(N : ℝ) / √(l : ℝ)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < √(N : ℝ) / √(l : ℝ))]
    exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans (le_max_left _ _)
  have step := (measureReal_mono hsub (measure_ne_top _ _)).trans key
  unfold sample
  refine step.trans ?_
  have hvle : v ≤ δ * (√(N : ℝ) / √(l : ℝ)) + u₀ :=
    max_le (le_add_of_nonneg_right hu₀.le) (le_add_of_nonneg_left (by positivity))
  have hq : 0 ≤ √(π / c') := Real.sqrt_nonneg _
  have e2 : √((N : ℝ) / l) = √(N : ℝ) / √(l : ℝ) := Real.sqrt_div' _ hl'.le
  rw [e2]
  have := mul_le_mul_of_nonneg_right hvle hq
  nlinarith

theorem perturb_gap (sc:Score P f A) (gap:projectedGap P 1 u ρ)
    (up:0<u) (j:Fin p) (b t e:ℝ) (ht:u≤|t|)
    (ok:|t| * (|e| * (1+A))≤cushion ρ):
    ‖SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*(tangentValue b (y j)+e*f y))‖
      ≤ρ+cushion ρ:=by
  let g:=fun y:Vec p=>tangentValue b (y j)
  let h:=fun y=>g y+e*f y
  have gm:Measurable g:=by unfold g tangentValue;fun_prop
  have hm:Measurable h:=gm.add (sc.meas.const_mul _)
  have sub: (fun y=>h y-g y)=fun y=>e*f y:=by funext y;unfold h;ring
  have si:Integrable (fun y=>h y-g y) (P:Measure (Vec p)):=by rw [sub];exact sc.int.const_mul _
  have q:=chf_map_perturb (P:Measure (Vec p)) hm gm si t
  simp_rw [show ∀y,h y-g y=e*f y from fun y=>congrFun sub y] at q
  simp_rw [abs_mul] at q
  rw [integral_const_mul] at q
  have map_phi (d:Vec p→ℝ) (dm:Measurable d):
      chf ((P:Measure (Vec p)).map d) t=
        SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*d y):=by
    rw [chf,integral_map dm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)];rfl
  rw [map_phi h hm,map_phi g gm] at q
  refine (norm_le_insert' _ _).trans (add_le_add (original_gap gap up j b t ht) (q.trans ?_))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (score_abs sc)
    (abs_nonneg _)) (abs_nonneg _)).trans ok


#print axioms half_conc_of_range
#print axioms perturb_gap
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
