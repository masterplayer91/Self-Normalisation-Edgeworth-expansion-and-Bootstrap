import RawCappedPlateau
section
open MeasureTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion

def arraySource {p k : ℕ} (a : Fin k → ℝ) (D : Fin k → Fin p → ℝ) (j : Fin p) :=
  ∑ i, a i * D i j

private theorem mark_contract {n p k : ℕ} (J : Finset (Fin p)) (τ : ℝ)
    (D E : Fin k → Fin p → ℝ) (a : Fin k → ℝ) (x : Fin n → Vec p) :
    (∑ i,a i*markedSample J τ (D i) (E i) x) =
      markedSample J τ (arraySource a D) (arraySource a E) x := by
  simp only [markedSample,cutPhase,arraySource,Finset.mul_sum,mul_add,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin k))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_add_distrib]

private theorem multiMark_meas {n p : ℕ} (J : Finset (Fin p)) (τ : ℝ) (u v : Fin p → ℝ) :
    Measurable (@markedSample n p J τ u v) :=
  Finset.measurable_sum _ (fun i _ => (cutPhase_measurable ..).comp (measurable_pi_apply i))

/-- The physical vector of numerators and capped denominator remainders, with
both blocks defined on the same original iid row sample. -/
def sampleCap {n p k : ℕ} (J : Finset (Fin p)) (D E Q : Fin k → Fin p → ℝ)
    (t : Fin k → ℝ) (τ b : ℝ) (χ : ℝ → ℝ) (x : Fin n → Vec p) (j : Fin k) :=
  markedSample J τ (D j) (E j) x - t j *
    (χ (markedSample J τ 0 (Q j) x/b)*root0 (markedSample J τ 0 (Q j) x))

theorem sampleCap_meas {n p k : ℕ} (J : Finset (Fin p)) (D E Q : Fin k → Fin p → ℝ)
    (t : Fin k → ℝ) (τ b : ℝ) (χ : ℝ → ℝ) (mχ : Measurable χ) :
    Measurable (@sampleCap n p k J D E Q t τ b χ) := by
  refine measurable_pi_lambda _ fun j => ?_
  let f := @markedSample n p J τ 0 (Q j)
  have mf : Measurable f := multiMark_meas ..
  have hr : Measurable (fun x => root0 (f x)) := by unfold root0; fun_prop
  exact (multiMark_meas ..).sub (((mχ.comp (mf.div_const b)).mul hr).const_mul _)

private theorem complex_separate {k : ℕ} (a ξ B t y : Fin k → ℝ) :
    Complex.exp (∑ j, contour a ξ j * ((B j-t j*y j : ℝ):ℂ)) =
      (Real.exp (∑ j, a j*B j):ℂ) *
        (Complex.exp (((∑ j, ξ j*B j : ℝ):ℂ)*Complex.I)*
        ∏ j,Complex.exp ((-contour a ξ j*(t j:ℂ))*(y j:ℂ))) := by
  simp only [Complex.ofReal_exp,←Complex.exp_sum,←Complex.exp_add,Complex.ofReal_sum,
    Finset.sum_mul,←Finset.sum_add_distrib]
  apply congrArg Complex.exp
  apply Finset.sum_congr rfl
  intro j _
  simp only [contour,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem sampleCap_transform {n p k : ℕ} (μ : Measure (Fin n → Vec p))
    (J : Finset (Fin p)) (D E Q : Fin k → Fin p → ℝ)
    (t : Fin k → ℝ) (τ d : ℝ) (χ : ℝ → ℝ) (mχ : Measurable χ) (a ξ : Fin k → ℝ) :
    let G := μ.map (sampleCap J D E Q t τ d χ)
    let f := cutPhase J τ (arraySource a D) (arraySource a E)
    let V (j : Fin k) := @markedSample n p J τ 0 (Q j)
    transform G (fun _=>1) id a ξ =
      ∫ x, (Real.exp (∑ i, f (x i)):ℂ) *
        (Complex.exp ((markedSample J τ (arraySource ξ D) (arraySource ξ E) x:ℂ)*Complex.I) *
        ∏ j,Complex.exp ((-contour a ξ j * (t j:ℂ))*
          ((χ (V j x/d)*root0 (V j x):ℝ):ℂ))) ∂μ := by
  intro G f V
  rw [transform_as_laplace]
  simp only [Complex.ofReal_one,one_mul,id_eq]
  let F := fun y : Vec k => Complex.exp (∑ j,contour a ξ j*(y j:ℂ))
  have mF : Measurable F := (Finset.measurable_sum _ (fun j _ =>
    (Complex.measurable_ofReal.comp (measurable_pi_apply j)).const_mul (contour a ξ j))).cexp
  change (∫ y, F y ∂μ.map (sampleCap J D E Q t τ d χ)) = _
  rw [integral_map (sampleCap_meas J D E Q t τ d χ mχ).aemeasurable mF.aestronglyMeasurable]
  apply integral_congr_ae; apply ae_of_all; intro x
  have e := complex_separate a ξ (fun j=>markedSample J τ (D j) (E j) x) t
    (fun j=>χ (V j x/d)*root0 (V j x))
  rw [mark_contract J τ D E a x, mark_contract J τ D E ξ x] at e
  exact e

/-- A bound for the transform of the pushforward physical law used in inversion.
The analytic assumptions beyond the row model are a numerical tilt budget, the
numerator frequency, and the fixed smooth cutoff only. -/
theorem sampleCap_transform_plateau {n p k dim : ℕ} (P : RowLaw p)
    (J : Finset (Fin p)) (hJ : J.Nonempty) (hk : J.card ≤ dim)
    {q M τ b ρ₀ ρ : ℝ} (hm : momentBound P q M) (hq : 2 ≤ q) (ht : 0 < τ)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ₀) (hρ : ρ < 1) (hC : projectedGap P dim b ρ₀)
    (D E Q : Fin k → Fin p → ℝ) (t a ξ : Fin k → ℝ)
    {r d K : ℝ} (hr : 0 ≤ r) (freq : r^2 ≤ ∑ j ∈ J, (arraySource ξ D j)^2)
    (budget : ρ₀ + 2*exp (2*exponentBound J τ (arraySource a D) (arraySource a E))*
      firstMomentBound J M (arraySource a D) (arraySource a E) + 2*(J.card*(M/τ^q)) ≤ ρ)
    (χ χ' χ'' : ℝ → ℝ) (c1 : ∀ y, HasDerivAt χ (χ' y) y)
    (c2 : ∀ y, HasDerivAt χ' (χ'' y) y) (c3 : Continuous χ'')
    (hd : 0 < d) (dh : d ≤ 1/4) (hK : 0 ≤ K)
    (sz : ∀ y, |χ y| ≤ K ∧ |χ' y| ≤ K ∧ |χ'' y| ≤ K)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0) :
    let μ := (P:Measure (Vec p))
    let G := (Measure.pi (fun _ : Fin n => μ)).map (sampleCap J D E Q t τ d χ)
    let f := cutPhase J τ (arraySource a D) (arraySource a E)
    let Z := ∫ z, Real.exp (f z) ∂μ
    let θ j := -contour a ξ j*(t j:ℂ)
    let C := 10*K*d^2
    let L (j : Fin k) := exp (|(θ j).re| *C)
    let U (j : Fin k) := ‖θ j‖*C
    ‖transform G (fun _=>1) id a ξ‖ ≤ Z^n *
      (exp (-(n:ℝ)*((1-ρ^2)/8)*min 1 (r^2/b^2)) *
        ∏ j, (1+4*π*(L j+1+L j*((U j)^2+U j)))) := by
  intro μ G f Z θ C L U
  have mχ : Measurable χ := (continuous_iff_continuousAt.mpr (fun y=>(c1 y).continuousAt)).measurable
  rw [sampleCap_transform (Measure.pi (fun _ : Fin n => μ)) J D E Q t τ d χ mχ a ξ]
  exact raw_capped_population_plateau P J hJ hk hm hq ht hb hρ₀ hρ hC
    (arraySource a D) (arraySource a E) (arraySource ξ D) (arraySource ξ E) Q θ hr freq
    budget χ χ' χ'' c1 c2 c3 hd dh hK sz off
end SelfNormalized.CutProjection
end
end
