import LocalDerivative

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.GrowingGaussian
open GaussianSymbols (wick)

def taylorWeight (j : ℕ) (t : ℝ) := t^j / j.factorial

private theorem weight_nonneg {t : ℝ} (ht : 0≤t) (j : ℕ) : 0≤taylorWeight j t := by
  unfold taylorWeight; positivity

private theorem weight_succ (j : ℕ) (t : ℝ) :
    ((j:ℝ)+1)*taylorWeight (j+1) t = t*taylorWeight j t := by
  unfold taylorWeight
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp; ring

private theorem weight_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (taylorWeight (j+1)) (taylorWeight j t) t := by
  have z := ((hasDerivAt_pow (j+1) t).div_const ((j+1).factorial:ℝ))
  unfold taylorWeight
  convert z using 1
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp; ring

def partialNorm : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, x, t => partialNorm m x t + |wick m x| * taylorWeight m t

def partialSlope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, x, t => partialSlope m x t + |wick (m+1) x| * taylorWeight m t

private theorem slope_deriv (m : ℕ) (x t : ℝ) :
    HasDerivAt (partialNorm (m+1) x) (partialSlope m x t) t := by
  induction m with
  | zero => simpa [partialNorm,partialSlope,taylorWeight,wick] using (hasDerivAt_const t (1:ℝ))
  | succ m ih => exact ih.add ((weight_deriv m t).const_mul _)

private theorem partial_mono (m : ℕ) (x : ℝ) {t : ℝ} (ht : 0≤t) :
    partialNorm m x t ≤ partialNorm (m+1) x t := by
  dsimp [partialNorm]
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (weight_nonneg ht _))

private theorem slope_bound (m : ℕ) (x : ℝ) {t : ℝ} (ht : 0≤t) :
    partialSlope m x t ≤ |x| * partialNorm m x t + t*partialNorm (m-1) x t := by
  induction m with
  | zero => simp [partialSlope,partialNorm]
  | succ m ih =>
    cases m with
    | zero => simp [partialSlope,partialNorm,wick,taylorWeight]
    | succ n =>
      have tri : |wick (n+2) x| ≤ |x| * |wick (n+1) x|+((n:ℝ)+1)*|wick n x| := by
        change |x*wick (n+1) x-((n:ℝ)+1)*wick n x| ≤ _
        simpa only [abs_mul,abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity)] using
          (abs_sub (x*wick (n+1) x) (((n:ℝ)+1)*wick n x))
      have mul := mul_le_mul_of_nonneg_right tri (weight_nonneg ht (n+1))
      have w := weight_succ n t
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at ih ⊢
      change partialSlope (n+1) x t + _ ≤ |x| * (partialNorm (n+1) x t+_)+ t*(partialNorm n x t+_)
      nlinarith only [ih,mul,congrArg (fun u : ℝ=>u*|wick n x|) w]

private theorem partial_zero (m : ℕ) (x : ℝ) : partialNorm (m+1) x 0=1 := by
  induction m with
  | zero => simp [partialNorm,wick,taylorWeight]
  | succ m ih => change partialNorm (m+1) x 0+_=1; rw [ih]; simp [taylorWeight]

/-- Gronwall for the finite absolute Hermite generating polynomial. There
is no assumption of a previously proved Hermite coefficient majorant. -/
theorem hermite_polynomial_bound (m : ℕ) (x : ℝ) {r : ℝ} (hr : 0≤r) :
    partialNorm (m+1) x r ≤ exp (r*|x|+r^2/2) := by
  let f (t:ℝ) := partialNorm (m+1) x t * exp (-(t*|x|+t^2/2))
  let df (t:ℝ) := (partialSlope m x t-partialNorm (m+1) x t*(|x|+t))*exp (-(t*|x|+t^2/2))
  have d (t : ℝ) : HasDerivAt f (df t) t := by
    have d0 : HasDerivAt (fun t:ℝ=> -(t*|x|+t^2/2)) (-(|x|+t)) t := by
      convert (((hasDerivAt_id t).mul_const |x|).add ((hasDerivAt_pow 2 t).div_const 2)).neg using 1; simp
    convert (slope_deriv m x t).mul d0.exp using 1; dsimp [df]; ring
  have down (t : ℝ) (ht : 0≤t) : df t ≤0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    have A := partial_mono m x ht
    have B : partialNorm (m-1) x t ≤ partialNorm m x t := by
      cases m with
      | zero => simp
      | succ k => simpa using partial_mono k x ht
    nlinarith [slope_bound m x ht,mul_le_mul_of_nonneg_left A (abs_nonneg x),
      mul_le_mul_of_nonneg_left (B.trans A) ht]
  have mono : AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t _=> (d t).continuousAt.continuousWithinAt) (fun t _=> (d t).hasDerivWithinAt)
    (fun t ht=>down t (interior_subset ht))
  have H := mono (left_mem_Ici) hr hr
  change partialNorm (m+1) x r*exp (-(r*|x|+r^2/2)) ≤ partialNorm (m+1) x 0*exp (-(0*|x|+0^2/2)) at H
  simp only [partial_zero,zero_mul,zero_pow (by decide : 2≠0),zero_div,add_zero,neg_zero,exp_zero,one_mul,
    exp_neg] at H
  have z := mul_le_mul_of_nonneg_right H (exp_pos (r*|x|+r^2/2)).le
  simpa [mul_assoc] using z

def safeRadius (L : ℝ) := (1/262144:ℝ) / sqrt L

private theorem radius_pos {L : ℝ} (hL : 1≤L) : 0<safeRadius L := by
  unfold safeRadius; exact div_pos (by norm_num) (sqrt_pos.2 (by linarith))

private theorem radius_exponent {L : ℝ} (hL : 1≤L) (x : ℝ) :
    safeRadius L*|x|+(safeRadius L)^2/2 ≤ (1/65536:ℝ)*(1+x^2/L) := by
  have hpos : 0<L := by linarith
  have s : 0<sqrt L := sqrt_pos.2 hpos
  have hs := sq_sqrt hpos.le
  have B : |x|/sqrt L ≤ (1+x^2/L)/2 := by
    have q := sq_nonneg (|x|/sqrt L-1)
    have eq : (|x|/sqrt L)^2=x^2/L := by rw [div_pow,sq_abs,hs]
    nlinarith
  have t : 0≤x^2/L := div_nonneg (sq_nonneg _) hpos.le
  have e : (safeRadius L)^2 = (1/262144:ℝ)^2/L := by rw [safeRadius,div_pow,hs]
  have e1 : (1/262144:ℝ)^2/L ≤ (1/262144:ℝ)^2 := (div_le_iff₀ hpos).mpr (by nlinarith)
  rw [e,safeRadius,div_mul_eq_mul_div,mul_div_assoc]
  linarith

theorem hermite_envelope (m : ℕ) {L : ℝ} (hL : 1≤L) (x : ℝ) :
    partialNorm (m+1) x (safeRadius L)-1 ≤ envelope L x :=
  sub_le_sub_right ((hermite_polynomial_bound m x (radius_pos hL).le).trans (exp_le_exp.mpr (radius_exponent hL x))) _

private theorem wick_cont : ∀m:ℕ, Continuous (wick m)
  | 0=>continuous_const
  | 1=>continuous_id
  | m+2=>(continuous_id.mul (wick_cont (m+1))).sub (continuous_const.mul (wick_cont m))

private theorem wick_int (m : ℕ) : Integrable (wick m) normal := by
  have sq := GaussianSymbols.wick_orthogonal m m
  simp at sq
  have hi : Integrable (fun x=>wick m x*wick m x) normal := by
    by_contra bad; rw [integral_undef bad] at sq
    have hp : (0:ℝ)<m.factorial := by exact_mod_cast Nat.factorial_pos m
    linarith
  have L2 : MemLp (wick m) 2 normal := (memLp_two_iff_integrable_sq (wick_cont m).aestronglyMeasurable).2
    (by simpa only [pow_two] using hi)
  exact L2.integrable (by norm_num)

private theorem wick_mean_zero (m : ℕ) : ∫x,wick (m+1) x ∂normal=0 := by
  have h := GaussianSymbols.wick_orthogonal (m+1) 0
  simpa [wick] using h

def localSeries : ℕ → Set ℝ → ℝ → ℝ
  | 0, I, _ => normal.real I
  | m+1, I, r => localSeries m I r + |∫x in I,wick (m+1) x ∂normal| * taylorWeight (m+1) r

private theorem partial_int (m : ℕ) (t : ℝ) : Integrable (fun x=>partialNorm m x t) normal := by
  induction m with
  | zero => exact integrable_zero _ _ _
  | succ m ih => exact ih.add ((wick_int m).abs.mul_const _)

private theorem local_contribution (m : ℕ) (I : Set ℝ) {t : ℝ} (ht : 0≤t) :
    localSeries m I t-normal.real I ≤ ∫x in I,(partialNorm (m+1) x t-1) ∂normal := by
  induction m with
  | zero => simp [localSeries,partialNorm,wick,taylorWeight]
  | succ m ih =>
    have hi := ((partial_int (m+1) t).restrict (s:=I)).sub (integrable_const (1:ℝ))
    change Integrable (fun x=>partialNorm (m+1) x t-1) (normal.restrict I) at hi
    have hj := (((wick_int (m+1)).restrict (s:=I)).abs.mul_const (taylorWeight (m+1) t))
    have eq (x:ℝ) : partialNorm (m+2) x t-1=partialNorm (m+1) x t-1 + |wick (m+1) x| * taylorWeight (m+1) t := by
      simp only [partialNorm]; ring
    simp_rw [eq]
    rw [integral_add hi hj,integral_mul_const,localSeries]
    have no := norm_integral_le_integral_norm (μ:=normal.restrict I) (wick (m+1))
    simp only [Real.norm_eq_abs] at no
    linarith [mul_le_mul_of_nonneg_right no (weight_nonneg ht (m+1))]

private theorem local_series_compl (m : ℕ) {I : Set ℝ} (hi : MeasurableSet I) (r : ℝ) :
    localSeries m I r-normal.real I=localSeries m Iᶜ r-normal.real Iᶜ := by
  induction m with
  | zero => simp [localSeries]
  | succ m ih =>
    have add := integral_add_compl (μ:=normal) hi (wick_int (m+1))
    rw [wick_mean_zero] at add
    have eq : |∫ x in I, wick (m+1) x ∂normal|=|∫ x in Iᶜ, wick (m+1) x ∂normal| := by
      have v : (∫x in I,wick (m+1) x ∂normal)= -(∫x in Iᶜ,wick (m+1) x ∂normal) := by linarith
      rw [v,abs_neg]
    simp only [localSeries,eq]; linarith

/-- The square-root localization concerns the actual Hermite coefficients
of every measurable coordinate event, for every order. -/
theorem gaussian_hermite_factor {L : ℝ} (hL : 1≤L) (m : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) :
    localSeries m I (safeRadius L) ≤ sqrt (normal.real I)*(1+4*exp (-4*L)) := by
  have one (A : Set ℝ) : localSeries m A (safeRadius L)-normal.real A ≤ ∫x in A,envelope L x ∂normal :=
    (local_contribution m A (radius_pos hL).le).trans
      (integral_mono ((partial_int _ _).restrict.sub (integrable_const _)) (envelope_integrable hL).restrict
        (hermite_envelope m hL))
  apply gaussian_series_factor hL hI
  · linarith [one I]
  · linarith [one Iᶜ,local_series_compl m hI (safeRadius L)]

end SelfNormalized.GrowingGaussian
