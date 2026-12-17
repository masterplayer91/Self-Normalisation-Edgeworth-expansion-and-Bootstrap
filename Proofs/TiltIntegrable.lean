import PhysicalCapDamping
section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich

/-- All finite real tilts of the actual cap law are integrable by deterministic
boundedness of the truncated coordinates. No row MGF is needed. -/
theorem sampleCap_integrable_tilt {n k p : ℕ} (μ : Measure (Fin n → Vec p)) [IsFiniteMeasure μ]
    (J : Finset (Fin p)) (D E Q : Fin k → Fin p → ℝ) (t a : Vec k) {τ : ℝ}
    (ht : 0 ≤ τ) (d K : ℝ) (χ : ℝ→ℝ) (mχ:Measurable χ) (chib : ∀ y, |χ y| ≤ K) :
    Integrable (fun y=>exp (dot a y)) (μ.map (sampleCap J D E Q t τ d χ)) := by
  let C := @sampleCap n p k J D E Q t τ d χ
  have mC : Measurable C := sampleCap_meas J D E Q t τ d χ mχ
  have root (v : ℝ) : |root0 v| ≤ 3+2*|v| := by
    have hs : sqrt (1+v) ≤ 2+|v| := (Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith [le_abs_self v,abs_nonneg v,sq_nonneg |v|])
    have z := abs_sub (sqrt (1+v)-1) (v/2)
    have w := abs_sub (sqrt (1+v)) 1
    rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at z
    rw [abs_of_nonneg (sqrt_nonneg _),abs_one] at w
    unfold root0
    linarith [abs_nonneg v]
  let L (u v : Fin p → ℝ) := (n : ℝ)*exponentBound J τ u v
  have mm (u v : Fin p → ℝ) (x : Fin n → Vec p) : |markedSample J τ u v x| ≤ L u v := calc
    _ ≤ ∑ i, |cutPhase J τ u v (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, exponentBound J τ u v := Finset.sum_le_sum (fun i _ => cutPhase_bounded J ht u v _)
    _ = _ := by simp [L]
  let b := fun j => L (D j) (E j) + |t j| *(K*(3+2*L 0 (Q j)))
  have bnd (x : Fin n → Vec p) (j : Fin k) : |C x j| ≤ b j := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    apply add_le_add (mm ..)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (t j))
    have u := mm 0 (Q j) x
    apply mul_le_mul (chib _) ((root _).trans (by linarith)) (abs_nonneg _)
    exact (abs_nonneg _).trans (chib 0)
  let Z := ∑ j, |a j| *b j
  have db (x : Fin n → Vec p) : dot a (C x) ≤ Z := by
    apply Finset.sum_le_sum; intro j _
    apply (le_abs_self _).trans
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (bnd ..) (abs_nonneg _)
  have me : Measurable (fun y : Vec k=>exp (dot a y)) := by unfold dot; fun_prop
  apply (integrable_map_measure me.aestronglyMeasurable mC.aemeasurable).mpr
  apply (integrable_const (μ:=μ) (exp Z)).mono' (me.comp mC).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖exp (dot a (C x))‖≤exp Z
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (db x)

/-- For a signed Gaussian proxy every real exponential tilt is integrable as
soon as the density has finite Gaussian L² norm. -/
theorem gaussian_signed_tilt_integrable {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Vec k) (g : Vec k → ℝ) (hg : MemLp g 2 (factorLaw A)) :
    Integrable (fun x=>g x*exp (dot a x)) (factorLaw A) := by
  apply hg.integrable_mul (q:=2)
  have me : Measurable (fun x : Vec k=>exp (dot a x)) := by unfold dot;fun_prop
  apply (memLp_two_iff_integrable_sq me.aestronglyMeasurable).mpr
  have mm : Measurable A.mulVec := by unfold Matrix.mulVec dotProduct;fun_prop
  apply (integrable_map_measure (me.pow_const 2).aestronglyMeasurable mm.aemeasurable).mpr
  let b := fun j => ∑ i, a i*A i j
  have db (x : Vec k) : dot a (A.mulVec x)= Occupancy.aff 0 b x := by
    simp only [Occupancy.aff,zero_add,b,dot,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have ne := congrFun (Occupancy.affine_mgf 0 b) 2
  change (∫x, exp (2*Occupancy.aff 0 b x) ∂freq k)=exp _ at ne
  have i : Integrable (fun x=>exp (2*Occupancy.aff 0 b x)) (freq k) :=
    Integrable.of_integral_ne_zero (ne.trans_ne (exp_pos _).ne')
  apply i.congr; apply ae_of_all; intro x
  change exp (2*Occupancy.aff 0 b x)=exp (dot a (A.mulVec x))^2
  rw [db,←Real.exp_nat_mul];norm_num
end SelfNormalized.CutProjection
end
end
