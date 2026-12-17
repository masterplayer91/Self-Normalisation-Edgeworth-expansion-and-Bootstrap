import PoissonLimit
namespace SelfNormalized.NormalizedBetaJet
open MeasureTheory ProbabilityTheory Filter Set Finset Real Polynomial Specification PositiveScalar BetaPopulation BetaSamplingJet
open BetaScalarCoefficient DeletedGaussianTail
open scoped Topology
noncomputable section
def terms (s:ℕ) (b:ℕ→ℝ):Polynomial ℝ:=∑k∈range s,monomial (k+1) (b (k+1))
theorem coeff_terms (s:ℕ) (b:ℕ→ℝ) (j:ℕ):
 (terms s b).coeff j=if 0<j ∧ j≤s then b j else 0:=by
 cases j with
 | zero=>simp [terms,finset_sum_coeff,coeff_monomial]
 | succ j=>simp [terms,finset_sum_coeff,coeff_monomial,Nat.succ_le_iff]
def a (s:ℕ) (x:ℝ) (j:ℕ):ℝ:=
 -signedCoefficient (row 1) gaussianIdentity (upper x) (s+1) j/(x^(3*j)*Q x)
def scalarJet (s:ℕ) (x:ℝ):Polynomial ℝ:=terms s (a s x)
def lead (s j:ℕ):ℝ:= -(BetaScalarCoefficient.actual (s+1) j).choose
def limiting (s:ℕ):Polynomial ℝ:=terms s (lead s)
theorem coefficients (s j:ℕ):
 Tendsto (fun x:ℝ=>(scalarJet s x).coeff j) atTop (𝓝 ((limiting s).coeff j)):=by
 simp only [scalarJet,limiting,coeff_terms]
 split
 · simpa only [a,lead,neg_div] using (BetaScalarCoefficient.actual (s+1) j).choose_spec.neg
 · exact tendsto_const_nhds
theorem stabilized (s:ℕ) (x:ℝ):signedCoefficient (row 1) gaussianIdentity (upper x) (s+2) 1=
 signedCoefficient (row 1) gaussianIdentity (upper x) 2 1:=by
 induction s with
 | zero=>rfl
 | succ s ih=>exact (Manuscript.coefficientOrderStable _ _ _ (by omega:1<s+2)).trans ih
theorem b1 (s:ℕ) (hs:0<s): (limiting s).coeff 1=2/21:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
 have H:=(BetaScalarCoefficient.actual (d+2) 1).choose_spec
 have e:=tendsto_nhds_unique (show Tendsto _ atTop (𝓝 _) from H) (by
   simpa [stabilized] using BetaCubic.leading : Tendsto (fun x:ℝ=>signedCoefficient (row 1) gaussianIdentity (upper x) (d+2) 1/(x^(3*1)*Q x)) atTop (𝓝 (-(2/21):ℝ)))
 simp [limiting,coeff_terms,lead,e]
theorem constTerm (x:ℝ) : gaussianBoundary (gaussianIdentity (p:=1)) (upper x) 0=Q x:=by
 rw [PositiveScalar.gaussian_identity_boundary]
 have e:=PositiveScalar.eval_preserve (gaussianReal 0 1) (m:=1) (0:Fin 1)
 have ee:MeasurePreserving (fun y:Vec 1=>y 0) (iidNormal 1) (gaussianReal 0 1):=e
 change (iidNormal 1).real ((fun y:Vec 1=>y 0) ⁻¹' Ioi x)=_
 rw [←map_measureReal_apply ee.measurable measurableSet_Ioi,ee.map_eq,←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one]
 rfl

theorem scaled_poly (s:ℕ) (x:ℝ) (qp:0<Q x):
 (1-jet 1 (s+1) (upper x)).comp (C ((x^3)⁻¹)*X)=
   C (Q x)*scalarJet s x+C (1-Q x):=by
 ext j
 rw [comp_C_mul_X_coeff,coeff_sub,coeff_add,coeff_C_mul]
 cases j with
 | zero=>simp [jet,finset_sum_coeff,coeff_monomial,scalarJet,coeff_terms,constTerm,coeff_C]
 | succ j=>
   by_cases hj:j<s
   · rw [coeff_jet _ (by omega) (by omega)]
     simp [scalarJet,coeff_terms,coeff_C,hj,Nat.succ_le_iff,a,coeff_one]
     rw [pow_mul,div_eq_mul_inv,mul_inv_rev]
     generalize signedCoefficient _ _ _ _ _ = v
     generalize ((x ^ 3) ^ (j + 1))⁻¹ = z
     linear_combination (v*z) * (mul_inv_cancel₀ qp.ne')
   · simp [jet,finset_sum_coeff,coeff_monomial,scalarJet,coeff_terms,coeff_C,Nat.succ_le_iff,hj,coeff_one]
end
end SelfNormalized.NormalizedBetaJet
#print axioms SelfNormalized.NormalizedBetaJet.scaled_poly
