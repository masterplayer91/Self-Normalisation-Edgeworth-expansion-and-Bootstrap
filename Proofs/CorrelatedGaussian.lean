import GaussianSplit
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open ShiftedInversion (freq)
open Specification

/-- Positive semidefinite square root of the residual covariance. The only
input is the lower quadratic-form bound for the given Gram matrix. -/
theorem exists_residual_factor {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) {κ:ℝ}
    (lo:∀z:Fin p→ℝ, κ*(∑i,(z i)^2)≤dotProduct z ((A*A.transpose).mulVec z)) :
    ∃C:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=C*C.transpose+Matrix.diagonal (fun _=>κ) := by
  let R:=A*A.transpose
  let U:=Matrix.diagonal (fun _:Fin p=>κ)
  have ps:(R-U).PosSemidef := by
    constructor
    · change (R-U).conjTranspose=R-U
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [R,U,Matrix.transpose_sub,Matrix.transpose_mul]
    · intro z
      have d : U.mulVec z=κ • z := by funext i;simp [U,Matrix.mulVec_diagonal]
      have starid : star z = z := star_trivial z
      rw [starid,Matrix.sub_mulVec,d,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      have sum : dotProduct z z=∑i,(z i)^2 := by simp [dotProduct,pow_two]
      rw [sum];exact sub_nonneg.mpr (lo z)
  let C:=ps.sqrt
  have sym : C.transpose=C := by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ps.posSemidef_sqrt.1
  have ss : C*C=R-U := ps.sqrt_mul_self
  refine ⟨C,?_⟩
  change R = C*C.transpose+U
  rw [sym,ss,sub_add_cancel]

private def scaledVec {p:ℕ} (σ:ℝ) (v:Fin p→ℝ) : Fin p→ℝ := fun i=>v i/σ

private theorem scaled_perturb {p:ℕ} (σ:ℝ) (v:Fin p→ℝ) (j:Fin p) (t:ℝ) :
    scaledVec σ (perturb v j t)=perturb (scaledVec σ v) j (t/σ) := by
  funext i; by_cases eq:i=j
  · subst i;simp [scaledVec,perturb,add_div]
  · simp [scaledVec,perturb,eq]

theorem scaled_mixture_word {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i))
    (σ:ℝ) (w:List (Fin p)) (v:Fin p→ℝ) :
    ddWord (fun u=>mixtureBox μ I Y (scaledVec σ u)) w v =
      σ⁻¹^w.length * ddWord (mixtureBox μ I Y) w (scaledVec σ v) := by
  have e : mixtureBox μ I Y=markedMixture μ I Y (fun _=>0) := by
    funext u;simp [mixtureBox,markedMixture,derivProduct,gd]
  induction w generalizing v with
  | nil=>simp [ddWord]
  | cons j w ih=>
    change deriv (fun t:ℝ=>ddWord _ w (perturb v j t)) 0=_
    simp_rw [ih,scaled_perturb,e,mixture_word_derivative μ I hi Y me]
    have d:HasDerivAt (fun t:ℝ=>t/σ) σ⁻¹ 0 := by simpa using (hasDerivAt_id (0:ℝ)).div_const σ
    have h:=markedMixture_step μ I hi Y me (fun i=>w.count i) j (scaledVec σ v)
    have d0 : (fun t:ℝ=>t/σ) 0=0:=zero_div σ
    rw [←d0] at h
    have hz := ((h.comp 0 d).const_mul (σ⁻¹^w.length)).deriv
    rw [Function.comp_def] at hz
    rw [hz,List.length_cons,pow_succ]
    have eq : Function.update (fun i=>w.count i) j (w.count j+1) = (fun i=>(j::w).count i) := by
      funext i;by_cases hi:i=j
      · subst i;simp [List.count_cons]
      · simp [List.count_cons,hi,Ne.symm hi]
    rw [eq];ring

/-- Full ordered translation estimate for the operator used in the
manuscript, for any Gram factor and any coordinate event. -/
theorem factor_box_derivative_bound {p:ℕ} (hp:0<p) (A:Matrix (Fin p) (Fin p) ℝ) {κ:ℝ} (hk:0<κ)
    (lo:∀z:Fin p→ℝ, κ*(∑i,(z i)^2)≤dotProduct z ((A*A.transpose).mulVec z))
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (m:ℕ) :
    (∑w:Fin m→Fin p,|ddWord (factorBox A I) (List.ofFn w) 0|) ≤
      (m.factorial:ℝ)*( (sqrt κ*safeRadius (1+log p))⁻¹ )^m *
      (sqrt (factorBox A I 0)*exp 4) := by
  let σ:=sqrt κ
  have hs:0<σ:=sqrt_pos.2 hk
  obtain ⟨C,hC⟩:=exists_residual_factor A lo
  have dc:A*A.transpose=C*C.transpose+Matrix.diagonal (fun _=>σ^2) := by simpa [σ,sq_sqrt hk.le] using hC
  let J (i:Fin p):Set ℝ:=(fun z:ℝ=>σ*z) ⁻¹' I i
  let Y (i:Fin p) (x:Fin p→ℝ):=C.mulVec x i/σ
  have hj (i:Fin p):MeasurableSet (J i):=(measurable_const.mul measurable_id) (hi i)
  have my (i:Fin p):Measurable (Y i) := by unfold Y Matrix.mulVec dotProduct;fun_prop
  have f:factorBox A I=(fun u=>mixtureBox (freq p) J Y (scaledVec σ u)) :=
      funext (factorBox_as_mixture A C hs dc I hi)
  have h:=ordered_mixture_box_derivatives hp (freq p) J hj Y my m
  dsimp only at h
  have z:scaledVec σ (0:Fin p→ℝ)=0 := by funext i;simp [scaledVec]
  simp only [f,scaled_mixture_word (freq p) J hj Y my,List.length_ofFn,z,abs_mul,abs_pow,
    abs_of_nonneg (inv_nonneg.mpr hs.le),←Finset.mul_sum]
  have v:=mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hs.le) m)
  convert v using 1; simp only [σ,mul_inv_rev,mul_pow]; ring

private def restrictedParams {p:ℕ} (u:Fin p→ℝ) : Params p:=Sum.elim u (fun _=>0)

private theorem translated_eval {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (I:Fin p→Set ℝ)
    (w:List (Fin p)) (v:Fin p→ℝ) :
    evalWord (gaussianBoundary A (Set.univ.pi I)) (w.map Sum.inl) (restrictedParams v)=
      ddWord (factorBox A I) w v := by
  induction w generalizing v with
  | nil=>
    unfold factorBox gaussianBoundary
    simp [evalWord,ddWord,restrictedParams,ShiftedInversion.freq,Matrix.mulVec,dotProduct,Measure.real]
  | cons j w ih=>
    change deriv (fun t:ℝ=>evalWord _ _ (Function.update (restrictedParams v) (.inl j) (restrictedParams v (.inl j)+t))) 0=_
    have eq (t:ℝ): Function.update (restrictedParams v) (.inl j) (restrictedParams v (.inl j)+t)=
        restrictedParams (perturb v j t):=by
      funext s;cases s with
      | inl i=>
        by_cases e:i=j
        · subst i;simp [restrictedParams,perturb]
        · simp [restrictedParams,perturb,e]
      | inr i=>simp [restrictedParams]
    simp_rw [eq,ih];rfl

/-- Exact pure-numerator words for the positive Gram reference
`Specification.gaussianBoundary` used by Theorems 2.1 and 2.5. -/
theorem gaussianBoundary_translation_bound {p:ℕ} (hp:0<p) (A:Matrix (Fin p) (Fin p) ℝ) {κ:ℝ} (hk:0<κ)
    (lo:∀z:Fin p→ℝ, κ*(∑i,(z i)^2)≤dotProduct z ((A*A.transpose).mulVec z))
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (m:ℕ) :
    (∑w:Fin m→Fin p,|evalWord (gaussianBoundary A (Set.univ.pi I)) ((List.ofFn w).map Sum.inl) 0|) ≤
      (m.factorial:ℝ)*( (sqrt κ*safeRadius (1+log p))⁻¹ )^m *
      (sqrt (gaussianBoundary A (Set.univ.pi I) 0)*exp 4) := by
  have z:restrictedParams (0:Fin p→ℝ)=0:=by funext s;cases s <;> rfl
  rw [←z]
  simp_rw [translated_eval]
  have H:=factor_box_derivative_bound hp A hk lo I hi m
  have eq:=translated_eval A I [] (0:Fin p→ℝ)
  change gaussianBoundary A (Set.univ.pi I) (restrictedParams 0)=factorBox A I 0 at eq
  rwa [eq]

end SelfNormalized.GrowingGaussian
