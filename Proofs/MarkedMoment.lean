import Self_Normalized_Bootstrap

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk

/-- Differentiating one affine power inside a bounded sample moment. -/
theorem bounded_affine_moment_deriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (U V W : Ω → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hW : Measurable W) (K : ℝ) (hK : 0 ≤ K)
    (bd : ∀ x, ‖U x‖ ≤ K ∧ ‖V x‖ ≤ K ∧ ‖W x‖ ≤ K) (r : ℕ) :
    HasDerivAt (fun z : ℂ => ∫ x, W x * (U x + z * V x)^r ∂μ)
      ((r : ℂ) * ∫ x, (W x * V x) * (U x)^(r-1) ∂μ) 0 := by
  let F := fun (z : ℂ) x => W x * (U x + z * V x)^r
  let D := fun (z : ℂ) x => (r : ℂ) * ((W x * V x) * (U x + z * V x)^(r-1))
  have hmF (z : ℂ) : Measurable (F z) := by unfold F; fun_prop
  have hmD (z : ℂ) : Measurable (D z) := by unfold D; fun_prop
  have hi : Integrable (F 0) μ := by
    apply (integrable_const (μ:=μ) (K*K^r)).mono' (hmF 0).aestronglyMeasurable
    filter_upwards with x
    simp only [F,zero_mul,add_zero,norm_mul,norm_pow]
    exact mul_le_mul (bd x).2.2 (pow_le_pow_left₀ (norm_nonneg _) (bd x).1 _) (by positivity) hK
  have hb : ∀ᵐ x ∂μ, ∀ z ∈ ball (0:ℂ) 1, ‖D z x‖ ≤ (r:ℝ)*((K*K)*(K+K)^(r-1)) := by
    filter_upwards with x
    intro z hz
    have zz : ‖z‖ ≤ 1 := le_of_lt (by simpa [mem_ball] using hz)
    have uv : ‖U x+z*V x‖ ≤ K+K :=
      (norm_add_le ..).trans (add_le_add (bd x).1 (by rw [norm_mul]; simpa using mul_le_mul zz (bd x).2.1 (norm_nonneg _) zero_le_one))
    simp only [D,norm_mul,norm_pow,Complex.norm_natCast]
    gcongr
    · exact (bd x).2.2
    · exact (bd x).2.1
  have hd : ∀ᵐ x ∂μ, ∀ z ∈ ball (0:ℂ) 1, HasDerivAt (fun w=> F w x) (D z x) z := by
    filter_upwards with x
    intro z _
    dsimp [F,D]
    convert (((((hasDerivAt_id' z).mul_const (V x)).const_add (U x)).pow r).const_mul (W x)) using 1 <;> ring
  have ans := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun w=>(hmF w).aestronglyMeasurable) hi (hmD 0).aestronglyMeasurable
    hb (integrable_const _) hd).2
  simpa [F,D,integral_const_mul] using ans

/-- The complete ordered coordinate derivative of a mixed sample moment.
The factorial vanishes automatically if more marks are applied than there are
square slots. -/
theorem affine_moment_partials {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} (T W : Ω → ℂ) (V : Fin k → Ω → ℂ)
    (ht : Measurable T) (hw : Measurable W) (hv : ∀ i, Measurable (V i))
    (K : ℝ) (hK : 0 ≤ K) (bd : ∀ y, ‖T y‖ ≤ K ∧ ‖W y‖ ≤ K ∧ ∀ i, ‖V i y‖ ≤ K)
    (r : ℕ) (w : List (Fin k)) (src : Fin k → ℂ) :
    orderedPartial (fun src' => ∫ y, W y*(T y+∑ i,src' i*V i y)^r ∂μ) w src =
      (r.descFactorial w.length : ℂ) *
        ∫ y, (W y * wordValue V w y)*(T y+∑ i,src i*V i y)^(r-w.length) ∂μ := by
  classical
  induction w generalizing src with
  | nil => simp [orderedPartial,wordValue]
  | cons j w ih =>
    simp only [orderedPartial,ih]
    let U := fun y => T y+∑ i,src i*V i y
    let B := fun y => W y*wordValue V w y
    have mm (v : List (Fin k)) : Measurable (wordValue V v) := by
      induction v with
      | nil => exact measurable_const
      | cons i l h => simpa [wordValue] using (hv i).mul h
    have bb (v : List (Fin k)) (y : Ω) : ‖wordValue V v y‖ ≤ K^v.length := by
      induction v with
      | nil => simp [wordValue]
      | cons i l h =>
        simpa [wordValue,pow_succ,mul_comm] using mul_le_mul ((bd y).2.2 i) h (norm_nonneg _) hK
    have ub (y : Ω) : ‖U y‖ ≤ K+∑ i,‖src i‖*K := by
      refine (norm_add_le ..).trans (add_le_add (bd y).1 ((norm_sum_le ..).trans (Finset.sum_le_sum ?_)))
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((bd y).2.2 i) (norm_nonneg _)
    have bB (y : Ω) : ‖B y‖ ≤ K*K^w.length := by
      exact (norm_mul ..).le.trans (mul_le_mul (bd y).2.1 (bb w y) (norm_nonneg _) hK)
    have rel (z : ℂ) (y : Ω) : T y+∑ i,(src i+ if i=j then z else 0)*V i y=U y+z*V j y := by
      simp [U,add_mul,Finset.sum_add_distrib,ite_mul,add_assoc]
    simp_rw [rel]
    let H := K+(∑ i,‖src i‖*K)+K*K^w.length
    have hs : 0≤∑ i,‖src i‖*K := Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) hK
    have hk' : 0≤K*K^w.length := by positivity
    have hd := bounded_affine_moment_deriv μ U (V j) B
      (ht.add (Finset.measurable_sum _ (fun i _=>(hv i).const_mul _))) (hv j) (hw.mul (mm w))
      H (by unfold H; positivity)
      (fun y=>⟨(ub y).trans (by unfold H;linarith),((bd y).2.2 j).trans (by unfold H;linarith),
        (bB y).trans (by unfold H;linarith)⟩) (r-w.length)
    rw [show (fun z : ℂ => (r.descFactorial w.length : ℂ) * ∫ y, W y * wordValue V w y * (U y + z * V j y) ^ (r - w.length) ∂μ) =
      (fun z : ℂ => (r.descFactorial w.length : ℂ) * ∫ y, B y * (U y + z * V j y) ^ (r - w.length) ∂μ) from rfl,
      (hd.const_mul (r.descFactorial w.length : ℂ)).deriv]
    simp only [List.length_cons,Nat.descFactorial_succ,Nat.cast_mul]
    simp only [wordValue,List.map_cons,List.prod_cons]
    simp only [B,U,wordValue,Nat.sub_sub,Nat.add_comm 1]
    ring_nf
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    ring

end SelfNormalized.ProjectionDisk
