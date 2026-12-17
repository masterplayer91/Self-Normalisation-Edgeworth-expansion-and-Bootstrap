import CanonicalCoefficients
import WickEnvelope
section
open MeasureTheory Complex
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OperatorCylinder
open SelfNormalized.GaussianSymbols SelfNormalized.Specification SelfNormalized.ShiftedInversion
open SelfNormalized.ProjectedSandwich SelfNormalized.ProjectionDisk

def canonicalJet {k} (B:Matrix (Fin k) (Fin k) ℝ) (s t:Vec k) (C:Terms k) :=
  whitePoly B (jetPoly s t C)

def canonicalDensity {k} (B:Matrix (Fin k) (Fin k) ℝ) (s t:Vec k) (C:Terms k) (x:Vec k) :=
  wickScore (coeffOf (canonicalJet B s t C)) (exponentOf (canonicalJet B s t C)) (B.mulVec x)

theorem white_cancel {k} (A B:Matrix (Fin k) (Fin k) ℝ) (inv:A*B=1) (z:Plane k) (P:RealSourcePoly k) :
    applySource (fun j=>∑ l,z l*(A l j:ℂ)) (whitePoly B P)=applySource z P := by
  rw [white_eval];apply congrArg (fun w=>applySource w P);funext j
  calc
    (∑ l,(B l j:ℂ)*∑ i,z i*(A i l:ℂ)) = ∑ i,z i*∑ l,(A i l:ℂ)*(B l j:ℂ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro l _;ring
    _= ∑ i,z i*(((A*B) i j:ℝ):ℂ) := by
      apply Finset.sum_congr rfl;intro i _
      rw [Matrix.mul_apply,Complex.ofReal_sum]
      simp
    _=z j := by simp [inv,Matrix.one_apply,apply_ite, mul_ite]

theorem canonical_transform {k} (A B:Matrix (Fin k) (Fin k) ℝ) (ba:B*A=1) (ab:A*B=1)
    (s t:Vec k) (C:Terms k) (a ξ:Vec k) :
    transform (factorLaw A) (canonicalDensity B s t C) id a ξ =orthantJetSymbol A s t C (contour a ξ) := by
  unfold canonicalDensity
  rw [correlated_wick_transform A B ba,ordinary_eval]
  rw [canonicalJet,white_cancel A B ab,jetPoly_symbol]
  exact mul_comm _ _

theorem canonical_regular {k} (A B:Matrix (Fin k) (Fin k) ℝ) (ba:B*A=1) (s t:Vec k) (C:Terms k) :
    Measurable (canonicalDensity B s t C) ∧ MemLp (canonicalDensity B s t C) 2 (factorLaw A) := by
  let P:=canonicalJet B s t C
  let c:=coeffOf P
  let e:=exponentOf P
  let M:=∑ i,‖c i‖
  have bnd (z:Plane k) (hz:∀j,‖z j‖≤1) : ‖ordinaryPolynomial (fun i=>(c i:ℂ)) e z‖≤M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum;intro i _
    rw [norm_mul,Complex.norm_real,norm_prod]
    apply mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun j _=>norm_nonneg _) _)
    intro j _;rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hz _)
  have est:=correlated_wick_energy A B ba c e (exponents_injective P) (exponent_degree P)
    (by norm_num : (0:ℝ)<1) le_rfl (by dsimp [M]; positivity) bnd
  exact ⟨est.1,est.2.1⟩

/-- The physical signed density used for Fourier inversion integrates to the
literal differential Edgeworth expression on its face. No identification of
these signed laws or polynomial coefficients needs to be assumed. -/
theorem canonical_orthant {k} (A B H:Matrix (Fin k) (Fin k) ℝ) (ba:B*A=1) (ab:A*B=1)
    (hH:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec k,l*qsize x≤GaussianOrthant.bil H x x)
    (J:Finset (Fin k)) (s t:Vec k) (sg:∀i,s i*s i=1) (C:Terms k) :
    (C.map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet J s t)) e.2 0)).sum =
      ∫y in faceSet J s t,canonicalDensity B s t C y ∂factorLaw A := by
  obtain ⟨f,mf,fi,fc,ft⟩:=nonlinear_jet_contour A H hH hl lo J s t sg C
  rw [fc]
  have face:MeasurableSet (faceSet J s t):=by
    simp only [faceSet,Set.setOf_forall]
    exact (isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).measurableSet
  have reg:=canonical_regular A B ba s t C
  apply SignedProjection.projected_mass_unique volume (factorLaw A) f (canonicalDensity B s t C) id id
    mf reg.1 fi (reg.2.integrable (by norm_num)) measurable_id measurable_id _ (faceSet J s t) face
  intro u
  let z:=contour (0:Vec k) u
  have wave (x:Vec k): SignedProjection.wave u x=Complex.exp (complexPair z x) := by
    unfold SignedProjection.wave SignedProjection.pair complexPair z contour
    congr 1
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_add,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;ring
  simp only [id_eq,wave,(ft z).2]
  have f:=canonical_transform A B ba ab s t C (0:Vec k) u
  rw [transform_as_laplace] at f
  exact f.symm
end SelfNormalized.OperatorCylinder
end
end
