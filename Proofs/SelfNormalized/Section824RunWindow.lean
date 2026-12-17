import SelfNormalized.Section824RunPath
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {Ω : Type*} {d : ℕ} {a δ α : ℝ}

abbrev Frequencies (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

/-- Truncate the Fourier integral to a polynomial box. -/
def freqBox (d n m : ℕ) : Set (Frequencies d) :=
  let Q := Icc (fun _ : Fin d => -((n:ℝ)^m)) (fun _ => (n:ℝ)^m)
  Q ×ˢ Q

def highWindow (d n m : ℕ) (α δ : ℝ) : Set (Frequencies d) :=
  {z ∈ freqBox d n m | δ*n ≤ pathEnergy α z.1 z.2}

theorem freqBox_compact (d n m : ℕ) : IsCompact (freqBox d n m) :=
  isCompact_Icc.prod isCompact_Icc

theorem highWindow_compact (d n m : ℕ) (α δ : ℝ) : IsCompact (highWindow d n m α δ) := by
  have h : Continuous (fun z : Frequencies d => pathEnergy α z.1 z.2) := by
    by_cases h : 1/2 ≤ α
    · simp only [pathEnergy_high h,energy]
      fun_prop
    · simp only [pathEnergy_low (lt_of_not_ge h),energy]
      fun_prop
  exact (freqBox_compact d n m).inter_right (isClosed_le continuous_const h)

theorem freqBox_volume (d n m : ℕ) :
    volume.real (freqBox d n m) = (2:ℝ)^(2*d) * (n:ℝ)^(m*(2*d)) := by
  let Q := Icc (fun _ : Fin d => -((n:ℝ)^m)) (fun _ => (n:ℝ)^m)
  have le : (fun _ : Fin d => -((n:ℝ)^m)) ≤ (fun _ => (n:ℝ)^m) :=
    fun _ => neg_le_self (by positivity)
  have eq : volume.real Q = (2*(n:ℝ)^m)^d := by
    unfold Q
    rw [measureReal_def,Real.volume_Icc_pi_toReal le]
    simp [sub_neg_eq_add,←two_mul]
  change ((volume : Measure (Fin d → ℝ)).prod volume).real (Q ×ˢ Q) = _
  rw [measureReal_prod_prod,eq,←pow_add,←two_mul,mul_pow,pow_mul (n:ℝ)]

theorem pathTransform_continuous (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n)) :
    Continuous (fun z : Frequencies d => pathTransform ν α Y x D z.1 z.2) := by
  letI : IsProbabilityMeasure (pathMeasure ν α) := path_prob ν ha
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => pathMeasure ν α)) :=
    Measure.pi.instIsProbabilityMeasure _
  have h (i) : Continuous (fun z : Fin d → ℝ => retained Y x D (normFreq n z) i) := by
    by_cases hi : i ∈ D
    · simp only [retained,if_pos hi]
      exact continuous_const
    · simp only [retained,if_neg hi,projection,normFreq]
      fun_prop
  unfold pathTransform phi
  refine continuous_of_dominated (bound:=fun _ => (1:ℝ)) (fun _ => ?_)
    (fun _ => ?_) (integrable_const _) (ae_of_all _ fun _ => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold pathPhase
    fun_prop
  · exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · unfold pathPhase
    apply Continuous.cexp
    apply Continuous.mul _ continuous_const
    apply Complex.continuous_ofReal.comp
    exact continuous_finset_sum _ fun i _ =>
      (((h i).comp continuous_fst).mul continuous_const).add
        (((h i).comp continuous_snd).mul continuous_const)

/-- The total absolute integral on the high window is bounded by its
box volume times the exponential damping. A continuous multiplier with
polynomial envelope is permitted, for example a Fourier derivative. -/
theorem integrated_high_window {Y : Fin d → Ω → ℝ}
    {x : Fin n → Ω} (good : PathDamping Y a x) (ap : 0 < a)
    (law : ν = runOneLaw ∨ ν = runTwoLaw) (ha : α ∈ Icc (0:ℝ) 1)
    {D : Finset (Fin n)} (small : D.card ≤ 4)
    (δ : ℝ) (m l : ℕ) (g : Frequencies d → ℂ) (gc : Continuous g)
    (gb : ∀ z ∈ highWindow d n m α δ, ‖g z‖ ≤ (n:ℝ)^l) :
    let F := fun z : Frequencies d => g z * pathTransform ν α Y x D z.1 z.2
    IntegrableOn F (highWindow d n m α δ) ∧
    (∫ z in highWindow d n m α δ, ‖F z‖) ≤
      (2:ℝ)^(2*d) * ((n:ℝ)^(l+m*(2*d)) * exp (-(a*min 1 δ)*n)) := by
  intro F
  have compact := highWindow_compact d n m α δ
  have fc : Continuous F := gc.mul (pathTransform_continuous ν ha Y x D)
  refine ⟨fc.continuousOn.integrableOn_compact compact,?_⟩
  let U := (n:ℝ)^l * exp (-(a*min 1 δ)*n)
  have pos : 0 ≤ U := by unfold U; positivity
  have bd (z : Frequencies d) (hz : z ∈ highWindow d n m α δ) : ‖‖F z‖‖ ≤ U := by
    rw [Real.norm_eq_abs, abs_norm]
    unfold F U
    rw [norm_mul]
    refine mul_le_mul (gb _ hz) ((good ν law α ha D small _ _).trans ?_)
      (norm_nonneg _) (by positivity)
    rw [exp_le_exp,neg_mul,neg_mul,mul_assoc,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ ap.le
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n),one_mul]
    exact min_le_min le_rfl hz.2
  have mass : volume.real (highWindow d n m α δ) ≤ volume.real (freqBox d n m) :=
    measureReal_mono (fun _ hz => hz.1) (freqBox_compact d n m).measure_lt_top.ne
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    compact.measure_lt_top bd).trans ((mul_le_mul_of_nonneg_left mass pos).trans_eq ?_))
  rw [freqBox_volume,pow_add]
  unfold U
  ring

end SelfNormalized.TwoRunBounds
end
