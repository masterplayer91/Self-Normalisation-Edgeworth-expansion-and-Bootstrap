import SignedRowSymbol
open MeasureTheory ProbabilityTheory Real Complex Finset
open scoped Matrix BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion OperatorCylinder Specification FixedDimension ProjectionDisk CutProjection RowCoefficient Experiments
open ProjectedSandwich (factorLaw)
def absorbPolynomial (c:ℝ):=8+48/c^3

theorem absorb_cube {e c:ℝ}(ep:0≤e)(cp:0<c):
    (1+sqrt e)^3≤absorbPolynomial c*Real.exp (c*e):=by
  have e1:1≤Real.exp (c*e):=Real.one_le_exp (mul_nonneg cp.le ep)
  by_cases h:e≤1
  · have root:sqrt e≤1:=by simpa using sqrt_le_sqrt h
    have cube:=pow_le_pow_left₀ (show 0≤1+sqrt e by positivity) (show 1+sqrt e≤2 by linarith) 3
    have pos:0≤48/c^3:=by positivity
    dsimp [absorbPolynomial]
    nlinarith only [cube,mul_le_mul_of_nonneg_left e1 (by positivity:0≤8+48/c^3),pos]
  · have eone:1≤e:=(lt_of_not_ge h).le
    have root:sqrt e≤e:=by nlinarith only [sq_sqrt ep,mul_le_mul_of_nonneg_left eone ep,sqrt_nonneg e]
    have cube:=pow_le_pow_left₀ (show 0≤1+sqrt e by positivity) (show 1+sqrt e≤2*e by linarith) 3
    have exp3:=Real.pow_div_factorial_le_exp (c*e) (mul_nonneg cp.le ep) 3
    have term:8*e^3 ≤ 48/c^3 * Real.exp (c*e):=by
      rw [div_mul_eq_mul_div];apply (le_div_iff₀ (pow_pos cp 3)).mpr
      norm_num [Nat.factorial] at exp3
      nlinarith only [exp3]
    dsimp [absorbPolynomial]
    nlinarith only [cube,term,Real.exp_pos (c*e)]

theorem weighted_transform_measurable {k}(G:Measure (V k))[IsProbabilityMeasure G]
    (g:V k→ℝ)(gm:Measurable g)(a:V k):
    Measurable (transform G g id a):=by
  simp_rw [funext (fun ξ=>transform_as_laplace G g id a ξ)]
  apply StronglyMeasurable.measurable;apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  dsimp [Function.uncurry,contour];fun_prop

theorem weighted_tilt_integrable {k}(A:Matrix (Fin k) (Fin k) ℝ)(g:V k→ℝ)(g2:MemLp g 2 (factorLaw A))(a:V k):
    Integrable (fun x=>g x*Real.exp (dot a x)) (factorLaw A):=by
  suffices h:MemLp (fun x:V k=>Real.exp (dot a x)) 2 (factorLaw A) from g2.integrable_mul h
  apply (memLp_two_iff_integrable_sq (show Measurable (fun x:V k=>Real.exp (dot a x)) by unfold dot;fun_prop).aestronglyMeasurable).2
  have eq(x:V k):Real.exp (dot a x)^2=Real.exp (dot (2 • a) x):=by
    rw [sq,←Real.exp_add];congr 1;simp only [dot,Pi.smul_apply,two_smul,add_mul,sum_add_distrib]
  simp_rw [eq];exact gaussian_tilt_integrable A _

def signedEnvelope (k:ℕ)(κ K U:ℝ):=
  Real.exp (K*k/2)*(1+((k:ℝ)+1)^3*3*(1+U))*absorbPolynomial (κ/4)

/-- The weighted transform of the actual signed Gaussian reference is uniformly
Gaussian-damped even when third absolute moments grow as fast as sqrt n. -/
theorem signed_reference_damping {k n:ℕ}(hk:0<k)(hn:0<n)(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ)
    {M₃ U κ K c:ℝ}(m0:0≤M₃)(u0:0≤U)(kp:0<κ)(Kp:0<K)(cl:c≤κ/4)
    (mom:momentBound P 3 M₃)(budget:M₃≤U*sqrt n)(std:standardRows P)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)(ξ:V k):
    ‖transform (factorLaw A) (frozenReference P A n 0) id 1 ξ‖ ≤
      signedEnvelope k κ K U*Real.exp (-c*rowEnergy ξ):=by
  let N:ℝ:=n;let h:=(sqrt N)⁻¹;let e:=rowEnergy ξ;let y:=1+sqrt e
  let z:=contour (1:V k) ξ
  let T:=((k:ℝ)+1)^3*3
  have z0:0≤T:=by dsimp [T];positivity
  have n1:1≤N:=by dsimp [N];exact_mod_cast hn
  have hp:0<h:=by dsimp [h];positivity
  have h1:h≤1:=by dsimp [h];apply inv_le_one_of_one_le₀;simpa using sqrt_le_sqrt n1
  have hs:h*sqrt N=1:=inv_mul_cancel₀ (sqrt_pos.mpr (by linarith : 0<N)).ne'
  have pay:h*(1+M₃)≤1+U:=by nlinarith only [mul_le_mul_of_nonneg_left budget hp.le,h1,congrArg (fun x=>x*U) hs]
  have e0:0≤e:=energy_nonneg _
  have y1:1≤y:=by dsimp [y];linarith only [sqrt_nonneg e]
  have y0:0≤y:=zero_le_one.trans y1
  have zbd(i):‖z i‖≤y:=by
    have w:|ξ i|≤sqrt e:=le_sqrt_of_sq_le (by rw [sq_abs];exact single_le_sum (fun j _=>sq_nonneg (ξ j)) (mem_univ i))
    change ‖((1:ℝ):ℂ)+(ξ i:ℂ)*Complex.I‖≤_
    exact (norm_add_le ..).trans (by simp [y,norm_mul,Real.norm_eq_abs,w])
  have ne:(univ:Finset (Fin k)).Nonempty:=⟨⟨0,hk⟩,mem_univ _⟩
  have rho:=(GrowingGaussian.population_precision P A kp Kp std sp fac).2.2.2.1
  have b:= (dependent_coeff_budget P univ ne 0 z (le_refl 3) mom m0 y0
    (fun i _=>zbd i) (fun _ _=>by simpa using y0) (fun i _ j _=>by simpa only [←fac,Matrix.mul_apply,Matrix.transpose_apply] using rho i j)).2
  simp only [card_univ,Fintype.card_fin] at b
  have pol:‖1+(h:ℂ)*firstTerm P univ 0 z‖≤(1+T*(1+U))*y^3:=by
    apply (norm_add_le ..).trans;rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le]
    have u:=mul_le_mul_of_nonneg_left b hp.le
    have q:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay z0) (pow_nonneg y0 3)
    dsimp [T] at *;nlinarith only [u,q,one_le_pow₀ (n:=3) y1]
  have eq:Complex.exp (refQuad P univ z)=transform (factorLaw A) (fun _=>1) id 1 ξ:=by
    have gram:A*A.transpose=correl P:=by ext i j;exact fac i j
    rw [gaussian_physical_transform,gram_symbol _ _ gram];rfl
  have ss(u:V k):κ*rowEnergy u≤GaussianOrthant.bil (A*A.transpose) u u ∧
      GaussianOrthant.bil (A*A.transpose) u u≤K*rowEnergy u:=by
    have gram:A*A.transpose=correl P:=by ext i j;exact fac i j
    simpa [gram,GaussianOrthant.bil,rowEnergy,mul_assoc] using sp u
  have ref:=(frozen_reference_facts P A n 0 (le_refl 3) kp Kp mom std sp fac).2.2.1 (1:V k) ξ
  rw [ref,norm_mul,show Complex.exp (refQuad P univ (contour 1 ξ))= _ from eq]
  have v:=(mul_le_mul (gaussian_contour_damping A ss ξ) pol (norm_nonneg _) (by positivity))
  have q:=absorb_cube (e:=e) (c:=κ/4) e0 (by linarith)
  have cc:0≤1+T*(1+U):=by positivity
  have cost:0≤absorbPolynomial (κ/4):=by dsimp [absorbPolynomial];positivity
  apply v.trans
  calc _ ≤ (Real.exp (K*k/2)*(1+T*(1+U))*absorbPolynomial (κ/4))*
      (Real.exp (-(κ/2)*e)*Real.exp ((κ/4)*e)) :=by
        have l:=mul_le_mul_of_nonneg_left q (mul_nonneg (mul_nonneg (Real.exp_pos (K*k/2)).le (Real.exp_pos (-(κ/2)*e)).le) cc)
        dsimp only [y] at *;nlinarith only [l]
       _ ≤_:=by
         rw [←Real.exp_add]
         change _≤(Real.exp (K*k/2)*(1+T*(1+U))*absorbPolynomial (κ/4))*Real.exp (-c*e)
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         apply Real.exp_le_exp.mpr;nlinarith only [mul_le_mul_of_nonneg_right cl e0]
#print axioms signed_reference_damping
end SelfNormalized.EmpiricalCube
