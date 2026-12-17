import WickContour
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.GaussianSymbols
open SelfNormalized.Specification SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich
open SelfNormalized.ProjectionDisk

def whiteReal {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (a : Vec k) (j : Fin k) :=
  ∑ l, a l*A l j
def whiteZ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (a ξ : Vec k) (j : Fin k) :=
  ∑ l,contour a ξ l*(A l j:ℂ)

private theorem white_repr {k} (A : Matrix (Fin k) (Fin k) ℝ) (a ξ : Vec k) (j : Fin k) :
    whiteZ A a ξ j = (whiteReal A a j:ℂ)+(whiteReal A ξ j:ℂ)*Complex.I := by
  simp only [whiteZ,whiteReal,contour,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    add_mul,Finset.sum_add_distrib]
  congr 1;apply Finset.sum_congr rfl;intro l _;ring

private theorem white_square {k} (A R : Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (a:Vec k) :
    ∑ j,(whiteReal A a j)^2=GaussianOrthant.bil R a a := by
  have wa : whiteReal A a = a ᵥ* A := rfl
  rw [wa]
  change _ = ∑ i, ∑ j,a i*(R i j*a j)
  simp only [← Finset.mul_sum]
  change _ = dotProduct a (R.mulVec a)
  rw [←fac,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
  simp [dotProduct,sq]

/-- Exact damping of the normalized Gaussian transform in physical coordinates. -/
theorem white_gaussian_modulus {k} (A R : Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (a ξ:Vec k) :
    ‖Complex.exp ((∑ j,(whiteZ A a ξ j)^2)/2)‖ =
      Real.exp (GaussianOrthant.bil R a a/2) * Real.exp (-GaussianOrthant.bil R ξ ξ/2) := by
  rw [Complex.norm_exp,←Real.exp_add,← white_square A R fac a,← white_square A R fac ξ]
  apply congrArg Real.exp
  simp only [Complex.div_ofNat_re, Complex.re_sum,white_repr,sq,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,sub_zero,add_zero,mul_zero,mul_one,zero_add,
    Finset.sum_sub_distrib]
  ring

/-- For an arbitrary degree-m polynomial, an inner bound on the translated
complex unit circle proves the exterior estimate for the signed transform.
The energy of the physical frequency enters only in the Gaussian factor. -/
theorem correlated_wick_exterior {k d m : ℕ} (A B R : Matrix (Fin k) (Fin k) ℝ) (inv:B*A=1)
    (fac:A*A.transpose=R) (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) (deg:∀ i,(∑j,e i j)≤m)
    (a v : Vec k) (r κ M : ℝ) (hM:0≤M)
    (lo:∀ x : Vec k,κ*(∑ i,(x i)^2)≤GaussianOrthant.bil R x x)
    (bound : ∀ w : ℂ, ‖w‖=1 → ‖ordinaryPolynomial (fun i=>(c i:ℂ)) e
      (fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*w)‖≤M) :
    let ξ := fun i => r*v i
    let g := fun y=>wickScore c e (B.mulVec y)
    ‖transform (factorLaw A) g id a ξ‖ ≤ exp (GaussianOrthant.bil R a a/2) *
      (((m+1:ℕ):ℝ)*M*(max 1 |r|)^m)*exp (-κ*(∑ i,(ξ i)^2)/2) := by
  intro ξ g
  have rate:=polynomial_on_line (fun i=>(c i:ℂ)) e (fun j=>(whiteReal A a j:ℂ))
    (fun j=>(whiteReal A v j:ℂ)*Complex.I) deg hM bound (r:ℂ)
  have ew (i : Fin k) : whiteReal A ξ i=r*whiteReal A v i := by
    simp only [whiteReal,ξ,Finset.mul_sum,mul_assoc]
  have we : whiteZ A a ξ = fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*(r:ℂ) := by
    funext j; rw [white_repr,ew];push_cast;ring
  rw [correlated_wick_transform A B inv c e a ξ,norm_mul]
  change ‖ordinaryPolynomial _ e (whiteZ A a ξ)‖*‖Complex.exp ((∑ j,(whiteZ A a ξ j)^2)/2)‖ ≤ _
  rw [white_gaussian_modulus A R fac,we]
  rw [Complex.norm_real,Real.norm_eq_abs] at rate
  have z0 := (exp_pos (GaussianOrthant.bil R a a/2)).le
  have eg : exp (-GaussianOrthant.bil R ξ ξ/2) ≤ exp (-κ*(∑ i,(ξ i)^2)/2) :=
    exp_le_exp.mpr (by linarith [lo ξ])
  apply (mul_le_mul rate (mul_le_mul_of_nonneg_left eg z0) (by positivity) (by positivity)).trans_eq
  ring
end SelfNormalized.GaussianSymbols
end
end
