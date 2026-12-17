import SampleRelative
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.Experiments SelfNormalized.ProjectionDisk
open SelfNormalized.EndpointVariance

/-- Re-express the scalar normalizer in the real tilt envelope as the iid
factor in the proven real-source disk estimate. -/
theorem normalizer_of_centered {p n:ℕ} (P:RowLaw p) (J:Finset (Fin p))
    (a v:Fin p→ℝ) (τ R M:ℝ)
    (h: (∫x:Fin n→Vec p,exp ((∑i,realLinear J a τ (x i))+(∑i,realSquares J v τ (x i))-R/2)
          ∂Measure.pi (fun _:Fin n=>(P:Measure (Vec p))))≤M) :
    (∫y,exp (cutPhase J τ a v y) ∂(P:Measure _))^n≤exp (R/2)*M := by
  letI Z (i:Fin n) : MeasureSpace (Vec p):=⟨(P:Measure (Vec p))⟩
  letI : ∀ (i:Fin n), SigmaFinite (@volume (Vec p) (Z i)):=fun i=>inferInstanceAs (SigmaFinite (P:Measure (Vec p)))
  let γ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let f:=fun y:Vec p=>cutPhase J τ a v y
  have prod:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Vec p) (fun _ y=>exp (f y)) Z (fun _=>inferInstanceAs (SigmaFinite (P:Measure (Vec p))))
  change (∫x,∏i,exp (f (x i)) ∂γ)=_ at prod
  have exact_ : (∫y,exp (f y) ∂(P:Measure _))^n =
    exp (R/2)*∫x:Fin n→Vec p,exp ((∑i,realLinear J a τ (x i))+(∑i,realSquares J v τ (x i))-R/2) ∂γ := by
    calc
      _=∏_i:Fin n,∫y,exp (f y) ∂(P:Measure _):=by simp
      _=∫x,∏i,exp (f (x i)) ∂γ:=prod.symm
      _=_ := by
        rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with x
        rw [←exp_sum,←exp_add]
        congr 1
        have eq (y:Vec p): f y=realLinear J a τ y+realSquares J v τ y:=by
          simp [f,cutPhase,realLinear,realSquares,Finset.sum_add_distrib]
        simp_rw [eq,Finset.sum_add_distrib];ring
  exact exact_.trans_le (mul_le_mul_of_nonneg_left h (exp_pos _).le)

theorem paper_ordinary_row_normalizer {q M A:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in Filter.atTop, ∀ {p n:ℕ} (P:RowLaw p) (J:Finset (Fin p)) (a b:Fin p→ℝ) (sym:Bool),
      0<n → 0<p → J.Nonempty → momentBound P q M → standardRows P →
      (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure _))=0) →
      tailScale n p q≤Real.exp (1-D) → (sym=false → (wScale n p)^s≤Real.exp (1-D)) →
      (J.card:ℝ)≤A*D → sourceMass J (fun i=>(a i:ℂ)) ≤ A*D^(3/2:ℝ)*paperX n p →
      sourceMass J (fun i=>(b i:ℂ))≤A*D^(5/2:ℝ)*(paperX n p)^2 →
      let τ := (D*paperX n p)⁻¹
      (∫y,Real.exp (cutPhase J τ a b y) ∂(P:Measure _))^n ≤Real.exp (realGaussianQuadratic P J a n/2)*2 := by
  filter_upwards [paper_real_normalizer hq hm a1 s hs] with D h
  intro p n P J a b sym hn hp hj hmo hst hz ht hc hJ ha hb τ
  exact normalizer_of_centered P J a b τ _ 2 (h P J a b sym hn hp hj hmo hst hz ht hc hJ ha hb)
end SelfNormalized.CutProjection
end
end
