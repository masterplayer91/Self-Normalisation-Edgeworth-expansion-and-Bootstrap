import HD44.WXDiffStep
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

namespace SlotDiff

def productAt (vs : List (Cvec n)) (w : Vec n) :=
  (vs.map (fun v => marked w v)).prod

theorem product_cont (vs : List (Cvec n)) : Continuous (productAt vs) := by
  induction vs with
  | nil => exact continuous_const (y := (1:ℂ))
  | cons v vs ih =>
    exact ((marked_cont n).clm_apply continuous_const).mul ih

theorem slot_list (hv : ν = W₁ ∨ ν = W₂) {h : Vec n → ℂ} (ch : Continuous h)
    (vs : List (Cvec n)) :
    vs.foldr symbolD (fun b => ∫ w, tilted h b w ∂sample ν n) =
      fun b => ∫ w, tilted (fun z => h z * productAt vs z) b w ∂sample ν n := by
  induction vs with
  | nil => simp [productAt]
  | cons v vs ih =>
    rw [List.foldr_cons,ih,slot_step hv (ch.mul (product_cont vs))]
    have e : (fun z => h z * productAt vs z * marked z v) =
        fun z => h z * productAt (v::vs) z := by
      funext z
      simp only [productAt,List.map_cons,List.prod_cons]
      ring
    rw [e]

theorem slot_fintype (hv : ν = W₁ ∨ ν = W₂) {h : Vec n → ℂ} (ch : Continuous h)
    (v : ι → Cvec n) :
    ((List.ofFn fun i => v ((Fintype.equivFin ι).symm i)).foldr symbolD
      (fun b : Fin n → ℂ => ∫ w, h w *
        Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n)) 0 =
    ∫ w, h w * ∏ j, (∑ i,v j i*((w i:ℂ)^2-1)) ∂sample ν n := by
  have e : (fun b : Fin n → ℂ => ∫ w, h w *
        Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n) =
      (fun b => ∫ w, tilted h b w ∂sample ν n) := by
    simp only [tilted,marked_eval]
  rw [e,slot_list hv ch]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [tilted,map_zero,Complex.exp_zero,mul_one,productAt,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply,marked_eval]
  congr 1
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

end SlotDiff

/-- All mixed derivatives of the centered quadratic slot transform
can be taken under the integral. The directions may be repeated. -/
theorem slot_symbolD (hv : ν = W₁ ∨ ν = W₂) (a : Fin n → ℂ) (v : ι → Fin n → ℂ) :
    ((List.ofFn fun i => v ((Fintype.equivFin ι).symm i)).foldr symbolD
      (fun b : Fin n → ℂ => ∫ w, Complex.cosh (∑ i, a i*(w i:ℂ)) *
        Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n)) 0 =
    ∫ w, Complex.cosh (∑ i,a i*(w i:ℂ)) * ∏ j, (∑ i,v j i*((w i:ℂ)^2-1)) ∂sample ν n := by
  apply SlotDiff.slot_fintype hv _ v
  exact Complex.continuous_cosh.comp (show Continuous
    (fun w : Vec n => ∑ i,a i*(w i:ℂ)) by fun_prop)

theorem slot_differentiable (hv : ν = W₁ ∨ ν = W₂) (a : Fin n → ℂ) :
    Differentiable ℂ (fun b : Fin n → ℂ => ∫ w, Complex.cosh (∑ i,a i*(w i:ℂ)) *
      Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n) := by
  have ch : Continuous (fun w : Vec n => Complex.cosh (∑ i,a i*(w i:ℂ))) :=
    Complex.continuous_cosh.comp (show Continuous (fun w : Vec n => ∑ i,a i*(w i:ℂ)) by fun_prop)
  intro b
  simpa only [SlotDiff.tilted,SlotDiff.marked_eval] using
    (SlotDiff.slot_deriv hv ch b).differentiableAt

theorem slot_word_differentiable (hv : ν = W₁ ∨ ν = W₂) (a : Fin n → ℂ)
    (L : List (Fin n → ℂ)) :
    Differentiable ℂ (L.foldr symbolD (fun b : Fin n → ℂ =>
      ∫ w, Complex.cosh (∑ i,a i*(w i:ℂ)) *
        Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n)) := by
  let h := fun w : Vec n => Complex.cosh (∑ i,a i*(w i:ℂ))
  have ch : Continuous h :=
    Complex.continuous_cosh.comp (show Continuous (fun w : Vec n => ∑ i,a i*(w i:ℂ)) by fun_prop)
  have e : (fun b : Fin n → ℂ => ∫ w, Complex.cosh (∑ i,a i*(w i:ℂ)) *
      Complex.exp (∑ i,b i*((w i:ℂ)^2-1)) ∂sample ν n) =
      (fun b => ∫ w, SlotDiff.tilted h b w ∂sample ν n) := by
    simp only [h,SlotDiff.tilted,SlotDiff.marked_eval]
  rw [e,SlotDiff.slot_list hv ch]
  exact fun b => (SlotDiff.slot_deriv hv (ch.mul (SlotDiff.product_cont L)) b).differentiableAt

end HD44.Six.Counts.SparseRank.Tiles
