import SelfNormalized.Section827SymmetrySlice
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff FourierTransform
open VectorFourier
variable {f:RankPlane p→ℂ} {s:NumSpace p}

theorem scatter_dual_symbol (g:ScatterSpace p→ℂ) (t:ScatterSpace p)
    {j:ℕ} (d:Fin j→ScatterSpace p):
    fourierPowSMulRight (scatterDual p) g t j d=
      Complex.I^j*(g t * (∏ i:Fin j, (↑(∑ l,t l*d i l):ℂ))):=by
  rw [fourierPowSMulRight_apply,smul_eq_mul,Complex.real_smul]
  simp only [scatterDual_apply,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_neg,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have e:-(2*(π:ℂ)*Complex.I) * (-((↑(2*π):ℂ))⁻¹)=Complex.I:=by
    push_cast
    field_simp [Real.pi_ne_zero]
  simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat] at *
  conv_rhs => rw [←e,mul_pow]
  ac_rfl

theorem scatter_integrable {j:ℕ} (hf:SmoothBand m k n H f)
    (hs:‖s‖≤(n:ℝ)^m) (hj:j≤12) (d:Fin j→ScatterSpace p):
    Integrable (fun t=>scatterWeight m n f (s,t) * (∏ i:Fin j,(↑(∑ l,t l*d i l):ℂ))) volume:=by
  have i:=integrable_fourierPowSMulRight (scatterDual p)
    (scatter_order_integrable hf hs j hj) (scatter_integrable_zero hf hs).aestronglyMeasurable
  have h:Integrable (fun t=>fourierPowSMulRight (scatterDual p)
      (fun t=>scatterWeight m n f (s,t)) t j d) volume:=
    (ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ScatterSpace p) ℂ d).integrable_comp i
  simp only [scatter_dual_symbol] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (pow_ne_zero j Complex.I_ne_zero)) _).mp h

/-- At zero scatter the moments of the normalized frequency weight are the
directional derivatives of the spatial profile, with the phase removed. -/
theorem scatter_moment {j:ℕ} (hf:SmoothBand m k n H f)
    (hs:‖s‖≤(n:ℝ)^m) (hj:j≤12) (d:Fin j→ScatterSpace p):
    (∫ t,scatterWeight m n f (s,t) * (∏ i:Fin j,(↑(∑ l,t l*d i l):ℂ))) =
      iteratedFDeriv ℝ j (fun y=>f (s,y)) 0 d/Complex.I^j:=by
  let g:=fun t=>scatterWeight m n f (s,t)
  have gm:AEStronglyMeasurable g volume:=(scatter_integrable_zero hf hs).aestronglyMeasurable
  have ig:=integrable_fourierPowSMulRight (scatterDual p) (scatter_order_integrable hf hs j hj) gm
  have dif:=VectorFourier.iteratedFDeriv_fourierIntegral (scatterDual p)
    (N:=(12:ℕ)) (fun r hr=>scatter_order_integrable hf hs r (by exact_mod_cast hr))
    gm (n:=j) (by exact_mod_cast hj)
  rw [eq_div_iff (pow_ne_zero _ Complex.I_ne_zero),mul_comm,←integral_const_mul,inverse_slice hf hs,
    dif,fourierIntegral_continuousMultilinearMap_apply' ig]
  apply integral_congr_ae
  filter_upwards with t
  simp only [scatter_dual_symbol]
  simp [g]

#print axioms scatter_moment

end SelfNormalized.TwoRunBounds
end
