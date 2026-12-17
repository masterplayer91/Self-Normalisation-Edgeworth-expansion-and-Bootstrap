import MixSplitLabels
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n m i : ℕ} {L : ℝ}
open scoped Classical ENNReal

theorem bound_restrict (P : RowLaw p) (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (B : Set (Vec p)) (mb : MeasurableSet B) :
    (P : Measure (Vec p)) (discard L)ᶜ * boundedLaw P L B =
      ((P : Measure (Vec p)).restrict (discard L)ᶜ) B := by
  let μ := (P : Measure (Vec p))
  let G := (discard (p:=p) L)ᶜ
  have gm : MeasurableSet G := (discard_meas _ _).compl
  have gp : 0 < μ.real G := by
    unfold G
    rw [measureReal_compl (discard_meas _ _),measureReal_univ_eq_one]
    exact sub_pos.mpr prob
  have eq : (fun x => ENNReal.ofReal (keepWeight P L x)) =
      G.indicator (fun _ => (μ G)⁻¹) := by
    funext x
    change ENNReal.ofReal (G.indicator (fun _ => (μ.real G)⁻¹) x) = _
    by_cases h : x ∈ G
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,ENNReal.ofReal_inv_of_pos gp,
        measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h, ENNReal.ofReal_zero]
  have gn : μ G ≠ 0 := by
    intro h; rw [measureReal_def,h,ENNReal.toReal_zero] at gp; exact lt_irrefl _ gp
  rw [boundedLaw,withDensity_apply _ mb,eq,lintegral_indicator gm,lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply gm,Measure.restrict_apply mb,
    ← mul_assoc,ENNReal.mul_inv_cancel gn (measure_ne_top μ G),one_mul,Set.inter_comm]

def refresh {S : Finset (Fin n)} (e : Fin m ≃ S) (z : Rows n p × Rows m p) : Rows n p :=
  fun j => if hj : j ∈ S then z.2 (e.symm ⟨j,hj⟩) else z.1 j

theorem refresh_meas {S : Finset (Fin n)} (e : Fin m ≃ S) :
    Measurable (refresh (p:=p) e) := by
  apply measurable_pi_lambda
  intro j
  unfold refresh
  by_cases h : j ∈ S
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).comp measurable_snd
  simp only [dif_neg h]
  exact (measurable_pi_apply _).comp measurable_fst

theorem refresh_law (P : RowLaw p) (prob : (P : Measure (Vec p)).real (discard L) < 1)
    {S T : Finset (Fin n)} (sub : S ⊆ T) (e : Fin m ≃ S) :
    MeasurePreserving (refresh e)
      (((rawSample P n).restrict (cell L T)).prod (goodRows P L m))
      ((rawSample P n).restrict (cell L T)) := by
  let μ := (P : Measure (Vec p))
  let ν := boundedLaw P L
  letI : IsProbabilityMeasure ν := (keepWeight_facts P L prob).2.2.2.1
  let R := fun j : Fin n => μ.restrict (cellSet L T j)
  have r : (rawSample P n).restrict (cell L T) = Measure.pi R :=
    Measure.restrict_pi_pi _ _
  rw [r]
  refine ⟨refresh_meas e, Eq.symm (Measure.pi_eq ?_)⟩
  intro B mb
  let U := fun j : Fin n => if j ∈ S then Set.univ else B j
  let W := fun k : Fin m => B (e k)
  have eq : refresh e ⁻¹' (Set.univ.pi B) = (Set.univ.pi U) ×ˢ (Set.univ.pi W) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro j
        by_cases b : j ∈ S
        · simp [U,b]
        simpa [U,b,refresh] using h j
      intro k
      simpa [W,refresh,(e k).property] using h (e k)
    · rintro ⟨u,w⟩ j
      by_cases b : j ∈ S
      · have t := w (e.symm ⟨j,b⟩)
        unfold W at t
        rw [e.apply_symm_apply] at t
        simpa [refresh,b] using t
      simpa [U,b,refresh] using u j
  rw [Measure.map_apply (refresh_meas e) (MeasurableSet.univ_pi mb),eq,Measure.prod_prod,
    Measure.pi_pi,goodRows,Measure.pi_pi]
  let V := fun j : Fin n => if j ∈ S then ν (B j) else 1
  have ve : (∏ k, boundedLaw P L (W k)) = ∏ j, V j := by
    have c := e.prod_comp (fun j : S => ν (B j))
    change (∏ k, ν (B (e k))) = _
    rw [c, ← prod_subtype S (fun j => Iff.rfl) (fun j => ν (B j))]
    simp only [V,← prod_filter]
    simp
  rw [ve, ← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  by_cases h : j ∈ S
  · simp only [U,V,if_pos h,R,cellSet,if_pos (sub h),Measure.restrict_apply_univ]
    exact bound_restrict P prob (B j) (mb j)
  simp [U,V,h]

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.refresh_law
