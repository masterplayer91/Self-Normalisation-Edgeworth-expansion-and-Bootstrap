import Wild45.Design
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/- Convergence in probability when the sample space changes with the index.
Events need no measurable-set hypothesis because .real uses outer measure. -/
section
variable {ι : Type} {Ω : ι → Type} [∀ i,MeasurableSpace (Ω i)] {l : Filter ι}
  {μ : ∀ i,Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

def chance (l : Filter ι) (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Filter (Σ i, Ω i) where
  sets := {E | Tendsto (fun i => (μ i).real {w | (⟨i,w⟩ : Σ i,Ω i) ∉ E}) l (𝓝 0)}
  univ_sets := by simp [tendsto_const_nhds]
  sets_of_superset := by
    intro A B h e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => measureReal_nonneg) (fun i => measureReal_mono (fun w hw ha => hw (e ha)))
  inter_sets := by
    intro A B a b
    change Tendsto _ l (𝓝 0) at a b
    have r := a.add b
    rw [zero_add] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun i => measureReal_nonneg) ?_
    intro i
    apply le_trans _ (measureReal_union_le _ _)
    exact measureReal_mono fun w hw => or_iff_not_imp_left.mpr
      (fun h hb => hw ⟨not_not.mp h,hb⟩)

theorem chance_fst (l : Filter ι) (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Tendsto Sigma.fst (chance l μ) l := by
  refine tendsto_def.mpr ?_
  intro S hS
  change Tendsto (fun i => (μ i).real {w | (⟨i,w⟩ : Σ i,Ω i) ∉ Sigma.fst ⁻¹' S}) l (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [hS] with i hi
  simp [hi]

theorem chance_bad {P : (Σ i, Ω i) → Prop}
    (h : ∀ᶠ x in chance l μ, P x) :
    Tendsto (fun i => (μ i).real {w | ¬ P ⟨i,w⟩}) l (𝓝 0) := h

theorem chance_small (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, Ω i → ℝ) (g : ι → ℝ)
    (fg : ∀ i, Integrable (f i) (μ i) ∧ (∫ w,f i w ∂μ i) ≤ g i)
    (fp : ∀ i w, 0 ≤ f i w) (lim : Tendsto g l (𝓝 0)) :
    Tendsto (fun z => f z.1 z.2) (chance l μ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  change Tendsto (fun i => (μ i).real {w | ¬ dist (f i w) 0 < ε}) l (𝓝 0)
  have e := lim.div_const ε
  rw [zero_div] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun _ => measureReal_nonneg) ?_
  intro i
  apply (le_div_iff₀ ep).mpr
  rw [mul_comm]
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (fp i _),not_lt]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fp i)) (fg i).1 ε).trans (fg i).2

theorem sq_to_zero {X : Type*} {L : Filter X} {f : X → ℝ}
    (h : Tendsto (fun x => (f x)^2) L (𝓝 0)) : Tendsto f L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [h.eventually (gt_mem_nhds (sq_pos_of_pos ep))] with x hx
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> nlinarith

theorem chance_squares (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, Ω i → ℝ) (g : ι → ℝ)
    (fg : ∀ i, Integrable (fun w => (f i w)^2) (μ i) ∧ (∫ w,(f i w)^2 ∂μ i) ≤ g i)
    (lim : Tendsto g l (𝓝 0)) :
    Tendsto (fun z => f z.1 z.2) (chance l μ) (𝓝 0) :=
  sq_to_zero (chance_small μ (fun i w => (f i w)^2) g fg (fun _ _ => sq_nonneg _) lim)

end

end Wild45
