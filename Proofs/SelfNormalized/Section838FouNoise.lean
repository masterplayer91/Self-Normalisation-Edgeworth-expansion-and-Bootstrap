import SelfNormalized.Section838FouKernel
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace Section811
/-- The polynomials `P_k`. -/
def gaussP : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | 1 => fun z => z
  | 2 => fun z => 1 + z ^ 2
  | 3 => fun z => 3 * z + z ^ 3
  | _ => fun _ => 0

theorem hasDerivAt_gaussE (k : ℕ) (hk : k < 3) (z : ℂ) :
    HasDerivAt (fun z => gaussP k z * Complex.exp (z ^ 2 / 2))
      (gaussP (k + 1) z * Complex.exp (z ^ 2 / 2)) z := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (z ^ 2 / 2)) (z * Complex.exp (z ^ 2 / 2)) z := by
    have := ((hasDerivAt_pow 2 z).div_const 2).cexp
    convert this using 1; push_cast; ring
  interval_cases k
  · simp only [gaussP]
    convert he.const_mul (1 : ℂ) using 1 <;> simp
  · simp only [gaussP]
    convert (hasDerivAt_id z).mul he using 1; simp; ring
  · simp only [gaussP]
    convert ((hasDerivAt_pow 2 z).const_add 1).mul he using 1; simp; ring

theorem complexMGF_gauss_eq : complexMGF id (gaussianReal 0 1) = fun z => Complex.exp (z ^ 2 / 2) := by
  funext z
  rw [complexMGF_id_gaussianReal]; congr 1; push_cast; ring

theorem iteratedDeriv_gaussE (k : ℕ) (hk : k ≤ 3) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (z ^ 2 / 2)) =
      fun z => gaussP k z * Complex.exp (z ^ 2 / 2) := by
  induction k with
  | zero => funext z; simp [gaussP]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext z
    exact (hasDerivAt_gaussE k (by omega) z).deriv

/-- **Gaussian exponential moments.** -/
theorem gauss_exp_moment (k : ℕ) (hk : k ≤ 3) (z : ℂ) :
    ∫ x, (x : ℂ) ^ k * Complex.exp (z * x) ∂(gaussianReal 0 1) =
      gaussP k z * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet, interior_univ]; exact Set.mem_univ _
  have := iteratedDeriv_complexMGF hz k
  rw [complexMGF_gauss_eq, iteratedDeriv_gaussE k hk] at this
  simpa using this.symm

theorem gauss_pow_exp_integrable (k : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (z * x)) (gaussianReal 0 1) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet, interior_univ]; exact Set.mem_univ _
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz k

theorem orthant_measurable {k : ℕ} (t : Fin k → ℝ) : MeasurableSet (orthant t) := by
  simp only [orthant, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

section
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

theorem smooth_set_eq (μ : Measure Ω) [SFinite μ] (g : Ω → ℝ) (hg : Measurable g)
    (hgi : Integrable g μ) (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0)
    {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) :
    ∫ y in S, smDens μ g X v y =
      ∫ x, g x * (Measure.pi fun _ : Fin k => gaussianReal 0 1).real
        {y | X x + Real.sqrt v • y ∈ S} ∂μ := by
  rw [smDens_setIntegral μ g hg hgi X hX hv hS]
  congr 1; funext x; congr 1
  have h := pi_gaussian_shift (X x) (Real.sqrt v)
  have hvv : (⟨Real.sqrt v ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    ext; simp [Real.sq_sqrt v.2]
  rw [hvv] at h
  rw [← h, map_measureReal_apply (by fun_prop) hS]
  rfl

theorem gauss_sq_integral : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := gauss_exp_moment 2 (by norm_num) 0
  simp [gaussP] at h
  have h' : ((∫ x, x ^ 2 ∂(gaussianReal 0 1) : ℝ) : ℂ) = ∫ x, (x : ℂ) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  exact_mod_cast h'.trans h

theorem gauss_tail_cheb {v : ℝ≥0} {d : ℝ} (hd : 0 < d) :
    (gaussianReal 0 1).real {x | d < |Real.sqrt v * x|} ≤ v / d ^ 2 := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := (gauss_pow_exp_integrable 2 0).norm
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Complex.norm_real, sq_abs]
  have hsub : {x : ℝ | d < |Real.sqrt v * x|} ⊆ {x | d ^ 2 ≤ v * x ^ 2} := fun x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 : d ^ 2 ≤ |Real.sqrt v * x| ^ 2 := pow_le_pow_left₀ hd.le hx.le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)] at h1
    exact h1
  have cheb := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun x => by positivity) (hsq.const_mul (v : ℝ)) (d ^ 2)
  rw [integral_const_mul, gauss_sq_integral, mul_one] at cheb
  have hpos : 0 < d ^ 2 := by positivity
  calc (gaussianReal 0 1).real {x | d < |Real.sqrt v * x|}
      ≤ (gaussianReal 0 1).real {x | d ^ 2 ≤ v * x ^ 2} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ v / d ^ 2 := by rw [le_div_iff₀ hpos]; linarith

theorem pi_coord_tail {v : ℝ≥0} {d : ℝ} (hd : 0 < d) (j : Fin k) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 1).real {y | d < |Real.sqrt v * y j|} ≤
      v / d ^ 2 := by
  classical
  have e : {y : Fin k → ℝ | d < |Real.sqrt v * y j|} =
      Set.univ.pi fun l => if l = j then {x : ℝ | d < |Real.sqrt v * x|} else Set.univ := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h l; split_ifs with hl
      · subst hl; exact h
      · trivial
    · intro h; simpa using h j
  rw [e, measureReal_def, Measure.pi_pi]
  have : ∏ l, (gaussianReal 0 1) (if l = j then {x : ℝ | d < |Real.sqrt v * x|} else Set.univ) =
      (gaussianReal 0 1) {x : ℝ | d < |Real.sqrt v * x|} := by
    rw [Finset.prod_eq_single j (fun l _ hl => by rw [if_neg hl, measure_univ])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
  rw [this]
  exact gauss_tail_cheb hd


/-- **Noise removal for a signed smoothed density.** -/
theorem noise_removal (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ) (hg : Measurable g)
    (hg2 : MemLp g 2 μ) (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin k → ℝ) {d : ℝ} (hd : 0 < d) :
    |(∫ x in X ⁻¹' orthant t, g x ∂μ) - ∫ y in orthant t, smDens μ g X v y| ≤
      Real.sqrt (∫ x, g x ^ 2 ∂μ) *
        (Real.sqrt (∑ j, μ.real {x | |X x j - t j| ≤ d}) + k * (v / d ^ 2)) := by
  set N := Measure.pi fun _ : Fin k => gaussianReal 0 1
  have hgi : Integrable g μ := hg2.integrable (by norm_num)
  rw [smooth_set_eq μ g hg hgi X hX hv (orthant_measurable t)]
  set A := X ⁻¹' orthant t
  set S := ⋃ j, {x | |X x j - t j| ≤ d}
  set D := {y : Fin k → ℝ | ∃ j, d < |Real.sqrt v * y j|}
  set Bs := {p : Ω × (Fin k → ℝ) | X p.1 + Real.sqrt v • p.2 ∈ orthant t}
  have hXj : ∀ j, Measurable fun x => X x j := fun j => (measurable_pi_apply j).comp hX
  have hA : MeasurableSet A := hX (orthant_measurable t)
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j =>
    measurableSet_le (((hXj j).sub_const _).abs) measurable_const
  have hB : MeasurableSet Bs := by
    have : Measurable fun p : Ω × (Fin k → ℝ) => X p.1 + Real.sqrt v • p.2 :=
      (hX.comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt v))
    exact this (orthant_measurable t)
  have agree : ∀ x ∉ S, ∀ y ∉ D, (x ∈ A ↔ (x, y) ∈ Bs) := by
    intro x hx y hy
    simp only [S, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hx
    simp only [D, Set.mem_setOf_eq, not_exists, not_lt] at hy
    simp only [A, Bs, Set.mem_preimage, Set.mem_setOf_eq, orthant, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun j => ?_
    have h1 := hx j
    have h2 := abs_le.mp (hy j)
    rcases lt_abs.mp h1 with h | h
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro hh <;> linarith
  have base := SelfNormalized.AuditRevision.signed_noise_transfer μ N g hg2 A S D Bs hA hS hB agree
  have eslice : ∀ x, N.real ((fun y => (x, y)) ⁻¹' Bs) =
      N.real {y | X x + Real.sqrt v • y ∈ orthant t} := fun x => rfl
  simp_rw [eslice] at base
  refine base.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.sqrt_nonneg _))
  · exact Real.sqrt_le_sqrt (measureReal_iUnion_fintype_le _)
  · have hD : D = ⋃ j, {y : Fin k → ℝ | d < |Real.sqrt v * y j|} := by
      ext y; simp [D]
    rw [hD]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ j, N.real {y : Fin k → ℝ | d < |Real.sqrt v * y j|} ≤ ∑ _j : Fin k, (v : ℝ) / d ^ 2 :=
          Finset.sum_le_sum fun j _ => pi_coord_tail hd j
      _ = k * (v / d ^ 2) := by simp

end

end Section811
end OrdinaryWildThreeHalves

#print axioms OrdinaryWildThreeHalves.Section811.noise_removal
