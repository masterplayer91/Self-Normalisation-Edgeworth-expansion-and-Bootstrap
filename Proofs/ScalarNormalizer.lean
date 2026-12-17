import IidTilt
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.ScalarNormalizer
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ProjectionDisk

private theorem short_power {z:ℝ} (zp:0≤z) {m n:ℕ} (mn:m≤n) (hn:z^n≤2) : z^m≤2 := by
  by_cases h : z≤1
  · exact (pow_le_one₀ zp h).trans (by norm_num)
  · exact (pow_le_pow_right₀ (le_of_not_ge h) mn).trans hn

/-- Centered real Laplace bounds for any number m≤n of the actual hard-truncated
rows, at the original n-row cutoff. The standardized one-coordinate Gaussian
centering is exactly α²/2 per row. This includes the vanishing-skewness branch
without requiring (log p)^3/n to be small. -/
theorem source {q M A:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in atTop,∀ {p n m:ℕ} (P:RowLaw p) (j:Fin p) (α β:ℝ) (sym:Bool),
    0<n → 0<p → m≤n → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-D) → (sym=false → (wScale n p)^s≤exp (1-D)) →
    |α|≤A*D^(3/2:ℝ)*paperX n p → |β|≤A*D^(5/2:ℝ)*(paperX n p)^2 →
    let τ := (D*paperX n p)⁻¹
    let θ := cutPhase {j} τ (fun _=>α) (fun _=>β)
    ((∫ x,exp (θ x-α^2/2) ∂(P:Measure (Vec p)))^m)≤2 := by
  filter_upwards [paper_real_normalizer hq hm a1 s hs,eventually_ge_atTop (1:ℝ)] with D norm d1
  intro p n m P j α β sym hn hp mn mom std zero tail cubic na nb τ θ
  have sz : (({j}:Finset (Fin p)).card:ℝ)≤A*D := by simp;exact one_le_mul_of_one_le_of_one_le a1 d1
  have aa : sourceMass {j} (fun _=>(α:ℂ))≤A*D^(3/2:ℝ)*paperX n p := by simpa [sourceMass] using na
  have bb : sourceMass {j} (fun _=>(β:ℂ))≤A*D^(5/2:ℝ)*(paperX n p)^2 := by simpa [sourceMass] using nb
  have h:=norm P {j} (fun _=>α) (fun _=>β) sym hn hp (Finset.singleton_nonempty _) mom std zero tail cubic sz aa bb
  letI : MeasureSpace (Vec p) := ⟨P⟩
  letI : IsProbabilityMeasure (volume : Measure (Vec p)) := P.2
  let f := fun x:Vec p=>θ x-α^2/2
  have prod : (∫ x:Fin n→Vec p,exp (∑ i,f (x i)) ∂(Measure.pi fun _=>(P:Measure _)))=
        (∫ x,exp (f x) ∂(P:Measure _))^n := by
    simp_rw [Real.exp_sum]
    simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) (fun x=>exp (f x))
  apply short_power (integral_nonneg fun _=>(exp_pos _).le) mn
  change (∫ x,exp (f x) ∂(P:Measure _))^n≤2
  rw [←prod]
  apply le_trans (le_of_eq _) h
  apply integral_congr_ae;apply ae_of_all;intro X
  apply congrArg exp
  simp only [f,θ,cutPhase,realLinear,realSquares,realGaussianQuadratic,Finset.sum_singleton,(std j).2,
    mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Eliminate the denominator in a marked-half mgf by combining it with the
full-sample likelihood normalizer. Only the two real-source upper bounds are used. -/
theorem compensate {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    (θ: X→ℝ) (tm:Measurable θ) {C:ℝ} (cp:0≤C) (bound:∀x,|θ x|≤C)
    (g:X→ℝ) (b:ℝ) (k l:ℕ)
    (zero: (∫ x,exp (θ x-b) ∂μ)^l ≤ 2)
    (shift:(∫ x,exp (θ x+g x-b) ∂μ)^k ≤ 2) :
    let Z:=∫ x,exp (θ x) ∂μ
    let ν:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ θ x))
    Z^(k+l)*(∫ x,exp (∑ i,g (x i)) ∂(Measure.pi (fun _:Fin k=>ν)))≤
      4*exp ((k+l:ℕ)*b) := by
  intro Z ν
  have zi : Integrable (fun x=>exp (θ x)) μ := (integrable_const (μ:=μ) (exp C)).mono'
    tm.exp.aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (bound x)).2)
  have zp : 0<Z := integral_exp_pos zi
  have c (F:X→ℝ) (m:ℕ) : (∫ x,exp (F x) ∂μ)^m=(∫ x,exp (F x-b) ∂μ)^m*exp ((m:ℝ)*b) := by
    have eq (x:X) : exp (F x)=exp (F x-b)*exp b := by rw [←exp_add];ring_nf
    simp only [eq,integral_mul_const,mul_pow,Real.exp_nat_mul]
  have fac := IidTilt.block_mgf μ θ tm cp bound k g
  change (∫ x,exp (∑ i,g (x i)) ∂(Measure.pi (fun _:Fin k=>ν)))= ( (∫ x,exp (θ x+g x) ∂μ)/Z)^k at fac
  rw [fac,pow_add,div_pow]
  calc
    _ = (∫ x,exp (θ x+g x) ∂μ)^k*Z^l := by field_simp;ring
    _ = ((∫ x,exp (θ x+g x-b) ∂μ)^k*(∫ x,exp (θ x-b) ∂μ)^l)*exp ((k+l:ℕ)*b) := by
      dsimp only [Z];rw [c (fun x=>θ x+g x) k,c θ l];push_cast;rw [add_mul,exp_add];ring
    _ ≤ _ := by gcongr; convert mul_le_mul shift zero (pow_nonneg (integral_nonneg (fun _=>(exp_pos _).le)) _) (by norm_num) using 1 <;> norm_num
end SelfNormalized.ScalarNormalizer
end
