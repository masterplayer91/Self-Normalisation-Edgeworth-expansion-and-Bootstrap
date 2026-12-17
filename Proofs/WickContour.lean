import TorusWick
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.GaussianSymbols
open SelfNormalized.Specification SelfNormalized.ShiftedInversion SelfNormalized.ProjectedSandwich
open SelfNormalized.ProjectionDisk

/-- Ordinary multivariate polynomials grow at most polynomially outside a unit
circle in any affine complex direction. The interior control is allowed to be
taken on the very same small disk as in the marked Taylor approximation. -/
theorem polynomial_on_line {k d m : ℕ} (c : Fin d → ℂ) (e : Fin d → Fin k → ℕ)
    (u v : Fin k → ℂ) (deg : ∀ i, (∑ j,e i j)≤m) {M : ℝ} (hm:0≤M)
    (bound : ∀ w : ℂ, ‖w‖=1 → ‖ordinaryPolynomial c e (fun j=>u j+v j*w)‖≤M)
    (z : ℂ) : ‖ordinaryPolynomial c e (fun j=>u j+v j*z)‖ ≤
      ((m+1:ℕ):ℝ)*M*(max 1 ‖z‖)^m := by
  classical
  let L := fun j => Polynomial.C (u j)+Polynomial.C (v j)*Polynomial.X
  let F := ∑ i,Polynomial.C (c i)*∏ j,(L j)^(e i j)
  have dL (j : Fin k) : (L j).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le
      (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  have dF : F.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply (Polynomial.natDegree_prod_le ..).trans
    apply le_trans _ (deg i)
    apply Finset.sum_le_sum; intro j _
    simpa using (Polynomial.natDegree_pow_le_of_le (e i j) (dL j))
  have ev (w : ℂ) : F.eval w = ordinaryPolynomial c e (fun j=>u j+v j*w) := by
    simp [F,L,ordinaryPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_prod]
  have rep (w : ℂ) : (∑ i : Fin (m+1),F.coeff (i:ℕ)*w^(i:ℕ)) =
      ordinaryPolynomial c e (fun j=>u j+v j*w) := by
    calc
      _= ∑ i ∈ Finset.range (m+1), F.coeff i * w^i :=
        Fin.sum_univ_eq_sum_range (fun i=>F.coeff i*w^i) (m+1)
      _=F.eval w := (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le dF) w).symm
      _=_ := ev w
  rw [←rep]
  exact univariate_exterior _ hm (fun w hw=>(rep w) ▸ bound w hw) z


private def pulled {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℂ) (j : Fin k) :=
  ∑ l,z l*(A l j:ℂ)

private theorem dot_pulled {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℂ) (x : Vec k) :
    (∑ j,z j*((A.mulVec x j:ℝ):ℂ)) = ∑ j,pulled A z j*(x j:ℂ) := by
  simp only [Matrix.mulVec,dotProduct,pulled,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem mul_exp_int {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ) :
    Integrable (fun x : Vec k => (∏ j,(wick (e j) (x j):ℂ)) *
      Complex.exp (∑ j,z j*(x j:ℂ))) (Measure.pi (fun _ : Fin k => normal)) := by
  let z' : Fin k → ℂ := fun i => (z i).re+Complex.I
  have nz (i : Fin k) : z' i≠0 := by intro h; have h' := congrArg Complex.im h; simp [z'] at h'
  have ne := (wick_product e z').trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun j _=>pow_ne_zero _ (nz j))) (Complex.exp_ne_zero _))
  have hi := Integrable.of_integral_ne_zero ne
  have mm : Measurable (fun x : Vec k => (∏ j,(wick (e j) (x j):ℂ))*
    Complex.exp (∑ j,z j*(x j:ℂ))) := by
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun j _ => Complex.continuous_ofReal.measurable.comp
        ((continuous_wick_polynomial _).measurable.comp (measurable_pi_apply j)))
    · fun_prop
  apply hi.norm.mono' mm.aestronglyMeasurable
  filter_upwards with x
  simp only [norm_mul,Complex.norm_exp,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  simp [z']

set_option maxHeartbeats 1400000 in
/-- The correlated Wick score that has the polydisk L² bound is the density
of the specified ordinary polynomial at every complex contour. -/
theorem correlated_wick_transform {k d : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (inv:B*A=1)
    (c : Fin d → ℝ) (e : Fin d → Fin k → ℕ) (a ξ : Vec k) :
    let z := contour a ξ
    let u (j : Fin k) := ∑ l,z l*(A l j:ℂ)
    let g := fun y=>wickScore c e (B.mulVec y)
    transform (factorLaw A) g id a ξ =
      ordinaryPolynomial (fun i=>(c i:ℂ)) e u * Complex.exp ((∑ j,u j^2)/2) := by
  intro z u g
  have ma (U : Matrix (Fin k) (Fin k) ℝ) : Measurable U.mulVec := by
    unfold Matrix.mulVec dotProduct;fun_prop
  have cs : Continuous (wickScore c e) :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_finset_prod _
      (fun j _=>(continuous_wick_polynomial (e i j)).comp (continuous_apply j))))
  have mg : Measurable g := cs.measurable.comp (ma B)
  rw [transform_as_laplace]
  simp only [id_eq]
  have mz : Measurable (fun y : Vec k => (g y:ℂ)*Complex.exp (∑ j,z j*(y j:ℂ))) := by
    apply Measurable.mul (Complex.continuous_ofReal.measurable.comp mg)
    fun_prop
  rw [factorLaw,integral_map (ma A).aemeasurable mz.aestronglyMeasurable]
  have cancel (x : Vec k) : g (A.mulVec x)=wickScore c e x := by
    simp only [g,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  let μ := Measure.pi (fun _ : Fin k=>normal)
  change (∫x : Vec k, (g (A.mulVec x):ℂ)*Complex.exp (∑ j,z j*((A.mulVec x j:ℝ):ℂ)) ∂μ) = _
  have changeVars (x : Vec k) : (g (A.mulVec x):ℂ)*Complex.exp (∑ j,z j*((A.mulVec x j:ℝ):ℂ)) =
      (wickScore c e x:ℂ)*Complex.exp (∑ j,u j*(x j:ℂ)) :=
    congrArg₂ (·*·) (congrArg Complex.ofReal (cancel x)) (congrArg Complex.exp (dot_pulled A z x))
  rw [integral_congr_ae (ae_of_all μ changeVars)]
  simp only [wickScore,ordinaryPolynomial,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _=>(mul_exp_int (e i) u).const_mul (c i:ℂ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,wick_product]
end SelfNormalized.GaussianSymbols
end
end
