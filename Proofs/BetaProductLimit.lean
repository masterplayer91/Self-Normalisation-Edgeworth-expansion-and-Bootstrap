import NormalizedBetaJet
namespace SelfNormalized.BetaProductLimit
open MeasureTheory ProbabilityTheory Filter Set Real Polynomial Specification PositiveScalar BetaPopulation BetaSamplingJet
open BetaScalarCoefficient DeletedGaussianTail BetaProductJet NormalizedBetaJet
open scoped Topology
noncomputable section
theorem actual (s:ℕ) (hs:2≤s): ∃ L∈Ioo (0:ℝ) 1, ∃ d:ℝ,d≠0 ∧
 ∀(p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto p atTop atTop→Tendsto x atTop atTop→
 Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L)→
 Tendsto (fun n=>signedCoefficient (row (p n)) gaussianIdentity (box (p n) (x n)) (s+1) s/(x n)^(3*s)) atTop (𝓝 d):=by
 obtain ⟨L,hl,h⟩:=PoissonLimit.intensity (s:=s) (B:=limiting s)
   (by simp [limiting,coeff_terms]) (by rw [b1 s (by omega)];norm_num)
 refine ⟨L,hl,_,h,?_⟩
 intro p x hp hx hq
 have H:=PoissonLimit.limit s p (fun n=>Q (x n)) (fun n=>scalarJet s (x n)) (limiting s) hp
   (fun n=>by simp [scalarJet,coeff_terms]) (fun j=>(coefficients s j).comp hx)
   (Eventually.of_forall fun n=>CriticalProducts.gaussian_survival_pos _) hq
 apply H.congr'
 filter_upwards [hp.eventually_gt_atTop 0] with n pn
 rw [←scaled_poly _ _ (CriticalProducts.gaussian_survival_pos _),←pow_comp,comp_C_mul_X_coeff,
   ←coeff_product pn (by omega:2≤s+1) _ _ (by omega:s<s+1),coeff_jet _ (by omega) (by omega),inv_pow,←pow_mul,div_eq_mul_inv]
end
end SelfNormalized.BetaProductLimit
#print axioms SelfNormalized.BetaProductLimit.actual
