import Self_Normalized_Bootstrap
import Mathlib.Analysis.Fourier.AddCircle
section
open MeasureTheory Real AddCircle
open scoped BigOperators ComplexConjugate ENNReal
noncomputable section
namespace SelfNormalized.GaussianSymbols
attribute [local instance] Real.fact_zero_lt_one
private abbrev T := AddCircle (1:ℝ)
private abbrev circleProb : Measure T := AddCircle.haarAddCircle
private def unitPhase (x : T) : ℂ := fourier 1 x
private theorem phase_pow (x : T) (a : ℕ) : unitPhase x ^ a = fourier (a:ℤ) x := by
  induction a with
  | zero => simp [fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add];rfl
private theorem circle_norm (x : T) : ‖unitPhase x‖ = 1 := by
  simp only [unitPhase,fourier_one,Circle.norm_coe]
private theorem pair_circle (a b : ℕ) :
    (∫ x : T, (starRingEnd ℂ) (unitPhase x^a) * unitPhase x^b ∂circleProb) =
      if a=b then 1 else 0 := by
  simp only [phase_pow]
  have h := (orthonormal_iff_ite.mp (@orthonormal_fourier (1:ℝ) _)) (a:ℤ) (b:ℤ)
  simpa only [fourierLp,ContinuousMap.inner_toLp,Nat.cast_inj,mul_comm] using h

private def torusWave {k : ℕ} (a : Fin k → ℕ) (x : Fin k → T) := ∏ j,unitPhase (x j)^a j
private def torusProb (k : ℕ) := Measure.pi (fun _ : Fin k => circleProb)
private theorem wave_cont {k : ℕ} (a : Fin k → ℕ) : Continuous (torusWave a) :=
  continuous_finset_prod _ (fun j _ => ((fourier 1).continuous.comp (continuous_apply j)).pow _)
private theorem wave_norm {k : ℕ} (a : Fin k → ℕ) (x : Fin k → T) : ‖torusWave a x‖=1 := by
  simp only [torusWave,norm_prod,norm_pow,circle_norm,one_pow,Finset.prod_const_one]
private theorem torus_gram {k : ℕ} (a b : Fin k → ℕ) :
    (∫ x, (starRingEnd ℂ) (torusWave a x)*torusWave b x ∂torusProb k) =
      if a=b then 1 else 0 := by
  classical
  let Z : Fin k → MeasureSpace T := fun _=>⟨circleProb⟩
  have form := @integral_fintype_prod_eq_prod ℂ _ (Fin k) _ (fun _=>T)
    (fun j x => (starRingEnd ℂ) (unitPhase x^a j)*unitPhase x^b j) Z
    (fun _ => inferInstanceAs (SigmaFinite circleProb))
  change (∫ x, ∏ j, ((starRingEnd ℂ) (unitPhase (x j)^a j)*unitPhase (x j)^b j) ∂torusProb k) =
    (∏ j, ∫ x : T, (starRingEnd ℂ) (unitPhase x^a j)*unitPhase x^b j ∂circleProb) at form
  simp only [torusWave,map_prod,←Finset.prod_mul_distrib,form,pair_circle]
  by_cases h : a=b
  · simp [h]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    simp only [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

def ordinaryPolynomial {k d : ℕ} (c : Fin d → ℂ) (e : Fin d → Fin k → ℕ) (z : Fin k → ℂ) :=
  ∑ i,c i * ∏ j,z j ^ (e i j)

private theorem squareTor {k d : ℕ} (e : Fin d → Fin k → ℕ) (b : Fin d → ℝ)
    (inj : Function.Injective e) (M : ℝ) (_hM : 0 ≤ M)
    (bound : ∀ x, ‖∑ i,(b i:ℂ)*torusWave (e i) x‖ ≤ M) :
    ∑ i,(b i)^2 ≤ M^2 := by
  classical
  let μ := torusProb k
  letI : IsProbabilityMeasure μ := @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ _
    (fun _ => inferInstanceAs (IsProbabilityMeasure circleProb))
  let g : (Fin k → T) → ℂ := fun x => ∑ i,(b i:ℂ)*torusWave (e i) x
  have cg : Continuous g := continuous_finset_sum _ (fun i _ => continuous_const.mul (wave_cont _))
  let f := fun i j (x : Fin k → T) => (starRingEnd ℂ) (torusWave (e i) x)*torusWave (e j) x
  have if_ i j : Integrable (f i j) μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    (((Complex.continuous_conj.comp (wave_cont _)).mul (wave_cont _)).aestronglyMeasurable)
    (ae_of_all _ (fun x=>by simp only [f,norm_mul,Complex.norm_conj,wave_norm,one_mul,le_refl]))
  have ew i j : (∫ x,f i j x ∂μ) = if i=j then 1 else 0 := by
    simpa only [f,μ,inj.eq_iff] using torus_gram (e i) (e j)
  have igg : (∫ x,(starRingEnd ℂ) (g x)*g x ∂μ)=∑ i, (b i:ℂ)^2 := by
    have ex (x : Fin k → T) : (starRingEnd ℂ) (g x)*g x=
        ∑ i,∑ j,((b i:ℂ)*(b j:ℂ))*f i j x := by
      simp only [g,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,f]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [ex]
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>(if_ i j).const_mul _))]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_finset_sum _ (fun j _=>(if_ i j).const_mul _)]
    simp_rw [integral_const_mul,ew]
    simp [mul_ite,sq]
  have hi : Integrable (fun x => (‖g x‖)^2) μ :=
    (integrable_const (μ:=μ) (M^2)).mono' (cg.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bound x) _)
  have igr : (∫x,‖g x‖^2 ∂μ) = ∑ i,(b i)^2 := by
    have em (z : ℂ) : (starRingEnd ℂ) z*z = ((‖z‖^2:ℝ):ℂ) := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp_rw [em] at igg
    rw [integral_complex_ofReal] at igg
    exact_mod_cast igg
  rw [←igr]
  have le := integral_mono hi (integrable_const (μ:=μ) (M^2)) (fun x=>pow_le_pow_left₀ (norm_nonneg _) (bound x) 2)
  simpa using le

/-- Orthogonality of torus monomials converts a complex polydisk supremum
to a weighted square sum of the coefficients of an ordinary finite polynomial. -/
theorem polydisk_coefficient_energy {k d : ℕ} (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ)
    (inj : Function.Injective e) {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (bound : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ ≤ r) →
       ‖ordinaryPolynomial (fun i => (c i:ℂ)) e z‖ ≤ M) :
    ∑ i,(c i * r^(∑ j,e i j))^2 ≤ M^2 := by
  apply squareTor e _ inj M hM
  intro x
  let z := fun j => (r:ℂ)*unitPhase (x j)
  have zz j : ‖z j‖ ≤ r := by simp [z,norm_mul,circle_norm,abs_of_nonneg hr]
  have H := bound z zz
  apply le_trans _ H
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [z,ordinaryPolynomial,torusWave,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

/-- The normalized Gaussian Hermite density of a degree-m polynomial
has an explicit L² bound from its supremum on one complex polydisk.
The number of monomials does not enter the inequality. -/
theorem wick_energy_from_polydisk {k d m : ℕ} (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ)
    (inj : Function.Injective e) (deg : ∀ i, (∑ j,e i j) ≤ m)
    {r M : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (hM : 0 ≤ M)
    (bound : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ ≤ r) →
       ‖ordinaryPolynomial (fun i => (c i:ℂ)) e z‖ ≤ M) :
    (∫ x:Fin k→ℝ,(∑ i,c i*∏ j,wick (e i j) (x j))^2
       ∂Measure.pi (fun _:Fin k=>normal)) ≤ (m.factorial:ℝ)*M^2/(r^m)^2 := by
  classical
  rw [symbol_energy]
  have diag (i l : Fin d) : (∏ j, if e i j=e l j then ((e i j).factorial:ℝ) else 0) =
      if i=l then ∏ j,((e i j).factorial:ℝ) else 0 := by
    by_cases il : i=l
    · subst l; simp
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp ((fun h=>il (inj h)) : e i≠e l)
      rw [if_neg il]; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp_rw [diag,mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have weight i : (∏ j, ((e i j).factorial:ℝ)) ≤ (m.factorial:ℝ) := by
    have a := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum Finset.univ (e i))
    exact_mod_cast a.trans (Nat.factorial_le (deg i))
  have l : (∑ i,c i*c i*∏ j, ((e i j).factorial:ℝ))*(r^m)^2 ≤
      (m.factorial:ℝ)*∑ i,(c i*r^(∑ j,e i j))^2 := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have pow := pow_le_pow_of_le_one hr.le h1 (deg i)
    have w := mul_le_mul (weight i) (pow_le_pow_left₀ (pow_nonneg hr.le _) pow 2)
      (sq_nonneg _) (by positivity)
    have wc := mul_le_mul_of_nonneg_left w (sq_nonneg (c i))
    nlinarith only [wc]
  apply (le_div_iff₀ (sq_pos_of_pos (pow_pos hr m))).mpr
  exact l.trans (mul_le_mul_of_nonneg_left (polydisk_coefficient_energy c e inj hr.le hM bound) (by positivity))


def wickScore {k d : ℕ} (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) (x : Fin k → ℝ) :=
  ∑ i,c i*∏ j,wick (e i j) (x j)

theorem continuous_wick_polynomial : ∀ n:ℕ, Continuous (wick n)
  | 0 => continuous_const
  | 1 => continuous_id
  | n+2 => (continuous_id.mul (continuous_wick_polynomial (n+1))).sub (continuous_const.mul (continuous_wick_polynomial n))

private theorem cwScore {k d : ℕ} (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) :
    Continuous (wickScore c e) := continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_finset_prod _ (fun j _ => (continuous_wick_polynomial _).comp (continuous_apply j))))

private theorem scoreLp {k d : ℕ} (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) :
    MemLp (wickScore c e) 2 (Measure.pi (fun _ : Fin k => normal)) := by
  let μ := Measure.pi (fun _ : Fin k => normal)
  have hm (i : Fin d) : MemLp (fun x : Fin k → ℝ => ∏ j,wick (e i j) (x j)) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((continuous_finset_prod _ (fun j _ =>
      (continuous_wick_polynomial _).comp (continuous_apply j))).aestronglyMeasurable)).mpr
    apply Integrable.of_integral_ne_zero
    have gram := tensor_gram (e i) (e i)
    simp only [if_true] at gram
    simp only [sq]
    exact gram.trans_ne (Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (Nat.factorial_ne_zero (e i j))))
  exact memLp_finset_sum _ (fun i _ => (hm i).const_mul (c i))

/-- Transport the proved Wick estimate to the physical, correlated Gaussian.
In particular both the L² membership and the boundary-strip norm follow from
the polynomial bound on its whitened polydisk. -/
theorem correlated_wick_energy {k d m : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (inv : B*A=1)
    (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) (inj : Function.Injective e)
    (deg : ∀ i, (∑ j,e i j) ≤ m) {r M : ℝ} (hr : 0<r) (h1:r≤1) (hM:0≤M)
    (bound : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ ≤ r) →
       ‖ordinaryPolynomial (fun i => (c i:ℂ)) e z‖ ≤ M) :
    let G := SelfNormalized.ProjectedSandwich.factorLaw A
    let g := fun y => wickScore c e (B.mulVec y)
    Measurable g ∧ MemLp g 2 G ∧ (∫x,(g x)^2 ∂G) ≤ (m.factorial:ℝ)*M^2/(r^m)^2 := by
  intro G g
  have mm (U : Matrix (Fin k) (Fin k) ℝ) : Measurable U.mulVec := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have gm : Measurable g := (cwScore _ _).measurable.comp (mm B)
  have cancel (x : Fin k → ℝ) : g (A.mulVec x)=wickScore c e x := by
    simp only [g,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  refine ⟨gm,?_,?_⟩
  · apply (memLp_map_measure_iff gm.aestronglyMeasurable (mm A).aemeasurable).mpr
    change MemLp (g ∘ A.mulVec) 2 _
    rw [show (g ∘ A.mulVec)=wickScore c e from funext cancel]
    exact scoreLp _ _
  · change (∫x,(g x)^2 ∂(SelfNormalized.ShiftedInversion.freq k).map A.mulVec)≤_
    rw [integral_map (mm A).aemeasurable (gm.pow_const 2).aestronglyMeasurable]
    simp only [cancel]
    exact wick_energy_from_polydisk c e inj deg hr h1 hM bound

/-- In a complex line through the real contour all degrees have coefficient
size at most the unit-circle bound. This gives polynomial growth in the
exterior direction, without loss in the dimension. -/
theorem univariate_exterior {m : ℕ} (c : Fin (m+1) → ℂ) {M : ℝ}
    (hM : 0 ≤ M)
    (bound : ∀ w : ℂ, ‖w‖ = 1 → ‖∑ i, c i*w^(i:ℕ)‖ ≤ M) (z : ℂ) :
    ‖∑ i,c i*z^(i:ℕ)‖ ≤ ((m+1:ℕ):ℝ)*M*(max 1 ‖z‖)^m := by
  classical
  let w : T → ℂ := unitPhase
  let g : T → ℂ := fun x => ∑ j,c j*(w x)^(j:ℕ)
  have cw : Continuous w := (fourier 1).continuous
  have cg : Continuous g := continuous_finset_sum _ (fun j _=>continuous_const.mul (cw.pow _))
  have bc (i : Fin (m+1)) : ‖c i‖≤M := by
    let f (j : Fin (m+1)) (x : T) := (starRingEnd ℂ) ((w x)^(i:ℕ))*(w x)^(j:ℕ)
    have fi (j : Fin (m+1)) : Integrable (f j) circleProb :=
      (integrable_const (μ:=circleProb) (1:ℝ)).mono'
        (((Complex.continuous_conj.comp (cw.pow _)).mul (cw.pow _)).aestronglyMeasurable)
        (ae_of_all _ (fun x=>by simp only [f,w,norm_mul,Complex.norm_conj,norm_pow,circle_norm,one_pow,one_mul,le_refl]))
    have e : (∫ x, (starRingEnd ℂ) ((w x)^(i:ℕ))*g x ∂circleProb)=c i := by
      have ex (x:T) : (starRingEnd ℂ) ((w x)^(i:ℕ))*g x=∑ j,c j*f j x := by
        simp only [g,Finset.mul_sum,f];apply Finset.sum_congr rfl;intro j _;ring
      simp_rw [ex]
      rw [integral_finset_sum _ (fun j _=>(fi j).const_mul _)]
      simp_rw [integral_const_mul, f,w,pair_circle]
      simp only [mul_ite,mul_one,mul_zero,Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have h:=norm_integral_le_of_norm_le (integrable_const (μ:=circleProb) M) (ae_of_all _ (fun x:T=> by
      show ‖(starRingEnd ℂ) ((w x)^(i:ℕ))*g x‖≤M
      rw [norm_mul,Complex.norm_conj,norm_pow,circle_norm,one_pow,one_mul]
      exact bound (w x) (circle_norm x)))
    simpa only [e,integral_const,measureReal_univ_eq_one,one_smul] using h
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin (m+1), M*(max 1 ‖z‖)^m := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul,norm_pow]
      apply mul_le_mul (bc i) _ (pow_nonneg (norm_nonneg _) _) hM
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ i.isLt))
    _ = _ := by simp [mul_assoc]

end SelfNormalized.GaussianSymbols
end
end
