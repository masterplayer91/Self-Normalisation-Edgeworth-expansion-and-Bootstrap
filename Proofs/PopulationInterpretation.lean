import PopulationResults
noncomputable section
namespace SelfNormalized.Manuscript
open MeasureTheory Specification Experiments RowCoefficient PopulationAssembly Real Matrix
open scoped BigOperators Matrix

/-- The factor quantified in the main rate always exists for the stipulated correlation law. -/
theorem exists_gaussian_factor {p} (P:RowLaw p) {κ K:ℝ} (kp:0≤κ) (sp:spectralBounds P κ K):
    ∃A:Matrix (Fin p) (Fin p) ℝ,∀i j,(∑l,A i l*A j l)=correl P i j:=by
  let R:Matrix (Fin p) (Fin p) ℝ:=correl P
  have ps:R.PosSemidef:=by
    refine ⟨?_,?_⟩
    · ext i j;simp [R,Matrix.conjTranspose_apply,correl,mul_comm]
    · intro z;change 0≤dotProduct z (R.mulVec z)
      apply (mul_nonneg kp (Finset.sum_nonneg fun i _=>sq_nonneg (z i))).trans
      simpa [R,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using (sp z).1
  have sy:ps.sqrt.transpose=ps.sqrt:=ps.posSemidef_sqrt.1
  have sq:ps.sqrt*ps.sqrt.transpose=R:=by rw [sy,ps.sqrt_mul_self]
  exact ⟨ps.sqrt,fun i j=>congrFun (congrFun sq i) j⟩

def coordinateScale {p}(a:Vec p)(x:Vec p):Vec p:=fun j=>a j*x j

def scaledRows {p}(P:RowLaw p)(a:Vec p):RowLaw p:=P.map (f:=coordinateScale a)
  ((measurable_pi_lambda _ fun j=>measurable_const.mul (measurable_pi_apply j)).aemeasurable)

/-- Positive coordinate changes of units preserve all sample ratios, even at a zero column. -/
theorem component_scale {n p}(x:Rows n p)(a:Vec p)(ha:∀j,0<a j)(j:Fin p):
    component (fun i=>coordinateScale a (x i)) j=component x j:=by
  simp only [component,columnNorm,coordinateScale,mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (ha j).le]
  exact mul_div_mul_left _ _ (ha j).ne'

/-- Therefore a rate for the standardized row law is a rate for the original
self-normalized statistic at arbitrary positive marginal variances. -/
theorem rectangleMass_scale {p} (P:RowLaw p)(a:Vec p)(ha:∀j,0<a j)(n:ℕ)(B:Set (Vec p))(hb:MeasurableSet B):
    rectangleMass (scaledRows P a) n B=rectangleMass P n B:=by
  let f:Rows n p→Rows n p:=fun x i=>coordinateScale a (x i)
  let t:Rows n p→Vec p:=fun x j=>component x j
  have m:Measurable t:=by dsimp [t,component,columnNorm];fun_prop
  have law:MeasurePreserving f (rowArray n P) (rowArray n (scaledRows P a)):=by
    apply measurePreserving_pi;intro i
    exact ⟨measurable_pi_lambda _ (fun j=>measurable_const.mul (measurable_pi_apply j)),rfl⟩
  change (rowArray n (scaledRows P a)).real (t ⁻¹' B)=(rowArray n P).real (t ⁻¹' B)
  rw [←law.map_eq,map_measureReal_apply law.measurable (m hb)]
  congr 1;ext x
  change t (f x)∈B↔t x∈B
  rw [show t (f x)=t x from funext (component_scale x a ha)]
/-- Atoms and the choice of a real square root of R do not change any
coefficient or the approximating measure. -/
theorem gram_invariance {p} (P:RowLaw p)(A C:Matrix (Fin p) (Fin p) ℝ)
    (fac:A*A.transpose=C*C.transpose)(B:Set (Vec p))(hb:MeasurableSet B)(s n:ℕ):
    expansion P A B s n=expansion P C B s n:=by
  have law:gaussianBoundary A B=gaussianBoundary C B:=by
    funext v
    let f:Vec p→Vec p:=fun y j=>(y j+v (.inl j))/sqrt (1+v (.inr j))
    have m:Measurable f:=by apply measurable_pi_lambda;intro i;dsimp only [f];fun_prop
    exact matchedGaussian A C fac (f ⁻¹' B) (m hb)
  simp only [expansion,signedCoefficient,law]
end SelfNormalized.Manuscript
