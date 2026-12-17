import SignedPhysicalRows
open MeasureTheory Finset Real Set Filter Matrix MvPolynomial
open scoped ContDiff BigOperators Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments FittedLevelJets

/-- Signed one- and two-row Gaussian reference contributions after integration
under the population or any discrete generating row law. The reference
numerators can be any coupled Gaussian draws; they cancel pointwise. -/
theorem integrated_signed_response {p n:ℕ}[NeZero n](A H:Mat (p+1))(k:Fourth (p+1))(g:Paired (p+1))(a:ℝ)
    (diag:∀i,(A*A.transpose) i i=1)(iv:H*(A*A.transpose)=1)
    {κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (sk:∀c,ContDiff ℝ 6 (fun S=>k S c))(sg:∀c d,ContDiff ℝ 6 (fun S=>g S c d))
    (P:RowLaw (p+1)){M:ℝ}(mom:momentBound P 6 M)(Z Z':Vec (p+1)→Vec (p+1))
    (c h:ℝ)(scale:(n:ℝ)*h^2=1):
    let μ:Measure (Vec (p+1)):=P
    let R:Entries (p+1):=A*A.transpose
    let J:=c+lin (k R) (moment P 4)+CubeTensorMoments.bil (g R) (moment P 3) (moment P 3)
    h^2*c + n*h^4*(∫x,signed4 A H k g a x (Z x) ∂μ)
      + (n.choose 2:ℝ)*h^6*(∫w:Vec (p+1)×Vec (p+1),signed33 A H k g a w.1 w.2 (Z w.1) (Z' w.2) ∂μ.prod μ)
      -J/(n:ℝ) = -CubeTensorMoments.bil (g R) (moment P 3) (moment P 3)/(n:ℝ)^2:=by
  intro μ R J
  have c₁(x:Vec (p+1)):signed4 A H k g a x (Z x)=coeff (power 4 0) (rowJet (k R) (g R) x 0):=
    (signed_coefficients A H k g a diag iv kp Kp ep al au sp sk sg x 0 (Z x) 0).1.trans (rowJet_response ..).1.symm
  have c₂(w:Vec (p+1)×Vec (p+1)):signed33 A H k g a w.1 w.2 (Z w.1) (Z' w.2)=coeff (power 3 3) (rowJet (k R) (g R) w.1 w.2):=
    (signed_coefficients A H k g a diag iv kp Kp ep al au sp sk sg w.1 w.2 (Z w.1) (Z' w.2)).2.trans (rowJet_response ..).2.symm
  simp_rw [c₁,c₂]
  exact finite_coeff_error P mom (k R) (g R) c h scale

/-- Conditional row moment tensors belonging to the exact finite bootstrap
sampling experiment.  The argument y may be the centered, or coordinatewise
rescaled centered, observations. -/
def atomParent {m p:ℕ}[NeZero m](y:Fin m→Vec p):RowLaw p:=
  ⟨((PMF.uniformOfFintype (Fin m)).map y).toMeasure,inferInstance⟩

theorem atom_integral {m p:ℕ}[NeZero m](y:Fin m→Vec p)(f:Vec p→ℝ)(fm:Measurable f):
    (∫u,f u ∂(atomParent y:Measure (Vec p)))=(∑i,f (y i))/(m:ℝ):=by
  have my:Measurable y:=measurable_of_finite _
  change (∫u,f u ∂((PMF.uniformOfFintype (Fin m)).map y).toMeasure)=_
  rw [←PMF.toMeasure_map y (PMF.uniformOfFintype (Fin m)) my,integral_map my.aemeasurable fm.aestronglyMeasurable,PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,←Finset.mul_sum]
  ring

theorem atom_sixth {m p:ℕ}[NeZero m](y:Fin m→Vec p):
    momentBound (atomParent y) 6 (∑j:Fin p, (∑i,|y i j|^6)/(m:ℝ)):=by
  intro j
  have my:Measurable y:=measurable_of_finite _
  have mf:Measurable (fun u:Vec p=>|u j|^(6:ℝ)):=by fun_prop
  constructor
  · change Integrable _ ((PMF.uniformOfFintype (Fin m)).map y).toMeasure
    rw [←PMF.toMeasure_map y (PMF.uniformOfFintype (Fin m)) my,integrable_map_measure mf.aestronglyMeasurable my.aemeasurable];exact Integrable.of_finite
  · rw [atom_integral y _ mf]
    simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using
      single_le_sum (s:=Finset.univ) (f:=fun j:Fin p=>(∑i,|y i j|^6)/(m:ℝ)) (fun i _=>by positivity) (mem_univ j)

theorem atom_moment {m p:ℕ}[NeZero m](y:Fin m→Vec p)(d:ℕ)(j:Slots p d):
    moment (atomParent y) d j=(∑i,mark d (y i) j)/(m:ℝ):=by
  exact atom_integral y _ (by unfold mark;fun_prop)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.integrated_signed_response
#print axioms SelfNormalized.CubeDensityChart.atom_sixth
