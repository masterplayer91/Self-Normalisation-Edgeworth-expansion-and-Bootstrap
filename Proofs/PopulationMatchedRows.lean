import PrimitiveMoments
import CorrelatedGaussian
open MeasureTheory Set Finset Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification

/-- Construct the Gram factor from the spectral assumptions on the row law.
The factor can have arbitrary off-diagonal entries. -/
theorem population_factor {p:ℕ} (P:RowLaw p) {κ K:ℝ} (hk:0≤κ)
    (spec:spectralBounds P κ K) :
    ∃ A : Matrix (Fin p) (Fin p) ℝ, A*A.transpose=correl P := by
  let R : Matrix (Fin p) (Fin p) ℝ := correl P
  have ps:R.PosSemidef := by
    constructor
    · change R.conjTranspose=R
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp [R,correl,mul_comm,Matrix.transpose_apply]
    · intro z
      rw [star_trivial z]
      have h:= (spec z).1
      apply (mul_nonneg hk (Finset.sum_nonneg (fun i _=>sq_nonneg (z i)))).trans
      simpa only [R,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc] using h
  have tr : ps.sqrt.transpose=ps.sqrt := by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ps.posSemidef_sqrt.1
  exact ⟨ps.sqrt,by rw [tr,ps.sqrt_mul_self]⟩

def gaussLin {p:ℕ} (v:Vec p) (z:Vec p) : ℝ := Occupancy.aff 0 v z

private theorem lin_meas {p:ℕ} (v:Vec p) : Measurable (gaussLin v) := by
  unfold gaussLin Occupancy.aff
  fun_prop

theorem gaussian_linear_moments {p:ℕ} (v w:Vec p) :
    Integrable (gaussLin v) (Occupancy.gaussianColumn p) ∧
    Integrable (fun z=>gaussLin v z*gaussLin w z) (Occupancy.gaussianColumn p) ∧
    (∫ z,gaussLin v z ∂Occupancy.gaussianColumn p)=0 ∧
    (∫ z,gaussLin v z*gaussLin w z ∂Occupancy.gaussianColumn p)=∑i,v i*w i := by
  let γ:=Occupancy.gaussianColumn p
  have lp (u:Vec p) : MemLp (gaussLin u) 2 γ :=
    (memLp_two_iff_integrable_sq (lin_meas u).aestronglyMeasurable).2 (Occupancy.square_integrable 0 u)
  have ip : Integrable (fun z=>gaussLin v z*gaussLin w z) γ := (lp v).integrable_mul (lp w)
  refine ⟨(lp v).integrable (by norm_num),ip,(Occupancy.moments 0 v).1,?_⟩
  have sq (u:Vec p):(∫z,gaussLin u z^2 ∂γ)=∑i,u i^2 := by
    simpa [gaussLin,Occupancy.var,γ] using (Occupancy.moments 0 u).2
  have fn (z:Vec p):gaussLin (v+w) z^2=gaussLin v z^2+gaussLin w z^2+2*(gaussLin v z*gaussLin w z) := by
    have a : gaussLin (v+w) z=gaussLin v z+gaussLin w z := by
      simp [gaussLin,Occupancy.aff,add_mul,Finset.sum_add_distrib]
    rw [a];ring
  have t := sq (v+w)
  simp_rw [fn] at t
  have iadd : Integrable (fun z=>gaussLin v z^2+gaussLin w z^2) γ := (lp v).integrable_sq.add (lp w).integrable_sq
  rw [integral_add iadd (ip.const_mul 2),
    integral_add (lp v).integrable_sq (lp w).integrable_sq,integral_const_mul,sq v,sq w] at t
  have expan (i:Fin p):(v+w) i^2=v i^2+w i^2+2*(v i*w i) := by simp only [Pi.add_apply];ring
  simp_rw [expan] at t
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at t
  change (∫ z,gaussLin v z*gaussLin w z ∂γ)=_
  linarith

/-- True population rows and an independent correlated Gaussian reference satisfy
the primitive moment equations for arbitrary first and scatter coordinates. -/
theorem population_matched_rows {p:ℕ} (P:RowLaw p) (std:standardRows P)
    {κ K:ℝ} (hk:0≤κ) (sp:spectralBounds P κ K)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U:Fin p→E) (S:Fin p→Fin p→E) (higher:Bool→(Vec p×Vec p)→E) :
    ∃ A : Matrix (Fin p) (Fin p) ℝ, A*A.transpose=correl P ∧
      let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
      MatchedPrimitives μ (liftedPair μ Prod.fst (fun x i=>gaussLin (A i) x.2) U S higher) := by
  obtain ⟨A,fac⟩:=population_factor P hk sp
  refine ⟨A,fac,?_⟩
  let γ:=Occupancy.gaussianColumn p
  let ν:Measure (Vec p):=P
  haveI : IsProbabilityMeasure ν := P.2
  have lp (i:Fin p) : MemLp (fun x:Vec p=>x i) 2 ν := by
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2
    apply Integrable.of_integral_ne_zero
    have h: (∫ x:Vec p,x i*x i ∂ν)=1 := (std i).2
    simpa only [pow_two,h] using (one_ne_zero : (1:ℝ)≠0)
  have first : MeasurePreserving Prod.fst (ν.prod γ) ν := ⟨measurable_fst,by simp [γ]⟩
  have second : MeasurePreserving Prod.snd (ν.prod γ) γ := ⟨measurable_snd,by simp [ν]⟩
  have fstInt {f:Vec p→ℝ} (h:Integrable f ν) := (first.integrable_comp h.aestronglyMeasurable).2 h
  have sndInt {f:Vec p→ℝ} (h:Integrable f γ) := (second.integrable_comp h.aestronglyMeasurable).2 h
  apply matched_lifted_pair
  · intro i; exact fstInt ((lp i).integrable (by norm_num))
  · intro i; exact sndInt (gaussian_linear_moments (A i) (A i)).1
  · intro i j; exact fstInt ((lp i).integrable_mul (lp j))
  · intro i j; exact sndInt (gaussian_linear_moments (A i) (A j)).2.1
  · intro i
    rw [integral_fun_fst (fun x:Vec p=>x i),integral_fun_snd (gaussLin (A i))]
    simp only [measureReal_univ_eq_one,one_smul]
    exact (std i).1.trans (gaussian_linear_moments (A i) (A i)).2.2.1.symm
  · intro i j
    rw [integral_fun_fst (fun x:Vec p=>x i*x j),integral_fun_snd (fun z=>gaussLin (A i) z*gaussLin (A j) z)]
    simp only [measureReal_univ_eq_one,one_smul]
    rw [(gaussian_linear_moments (A i) (A j)).2.2.2]
    exact (congrFun (congrFun fac i) j).symm
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.population_matched_rows
