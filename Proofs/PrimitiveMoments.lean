import PrimitivePair
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]

/-- Linear and quadratic increments for a genuine observed row, and the
Gaussian-numerator/deterministic-scatter reference. Scale factors may be
absorbed in U and S. Higher marks enter the residual and are unrestricted here. -/
def liftedPair {d:ℕ} (μ:Measure Ω) (y z : Ω→Fin d→ℝ) (U:Fin d→E) (S:Fin d→Fin d→E)
    (higher : Bool→Ω→E) : Marks Ω E where
  u := fun b x => if b then ∑i,(y x i) • U i else ∑i,(z x i) • U i
  s := fun b x => if b then ∑i,∑j,(y x i*y x j) • S i j
       else ∑i,∑j,(∫w,y w i*y w j ∂μ) • S i j
  k := higher

private theorem expand_lin {d:ℕ} (L:E→L[ℝ]ℝ) (A:Fin d→ℝ) (U:Fin d→E) :
    L (∑i,A i • U i)=∑i,A i * L (U i) := by simp

private theorem expand_bilin {d:ℕ} (B:E→L[ℝ]E→L[ℝ]ℝ) (A:Fin d→ℝ) (U:Fin d→E) :
    B (∑i,A i • U i) (∑i,A i • U i)=∑i,∑j,(A i*A j) * B (U i) (U j) := by
  simp [ContinuousLinearMap.sum_apply,Finset.mul_sum,mul_assoc,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem matched_lifted_pair {d:ℕ} (μ:Measure Ω) [IsProbabilityMeasure μ]
    (y z : Ω→Fin d→ℝ) (U:Fin d→E) (S:Fin d→Fin d→E) (higher:Bool→Ω→E)
    (fy:∀i,Integrable (fun w=>y w i) μ) (fz:∀i,Integrable (fun w=>z w i) μ)
    (qy:∀i j,Integrable (fun w=>y w i*y w j) μ)
    (qz:∀i j,Integrable (fun w=>z w i*z w j) μ)
    (same1:∀i,(∫w,y w i ∂μ)=∫w,z w i ∂μ)
    (same2:∀i j,(∫w,y w i*y w j ∂μ)=∫w,z w i*z w j ∂μ) :
    MatchedPrimitives μ (liftedPair μ y z U S higher) := by
  classical
  let f (x : Ω→Fin d→ℝ) (A : Fin d→ℝ) (w:Ω):=∑i,x w i*A i
  let g (x : Ω→Fin d→ℝ) (A : Fin d→Fin d→ℝ) (w:Ω):=∑i,∑j,(x w i*x w j)*A i j
  have fi (x : Ω→Fin d→ℝ) (A : Fin d→ℝ) (i:∀j,Integrable (fun w=>x w j) μ) :
      Integrable (f x A) μ := integrable_finset_sum _ (fun j _=>(i j).mul_const _)
  have gi (x : Ω→Fin d→ℝ) (A : Fin d→Fin d→ℝ) (i:∀j l,Integrable (fun w=>x w j*x w l) μ) :
      Integrable (g x A) μ := integrable_finset_sum _ (fun j _=> integrable_finset_sum _ (fun l _=>(i j l).mul_const _))
  have mf (x : Ω→Fin d→ℝ) (A : Fin d→ℝ) (i:∀j,Integrable (fun w=>x w j) μ) :
      (∫w,f x A w ∂μ)=∑j,(∫w,x w j ∂μ)*A j := by
    unfold f
    rw [integral_finset_sum _ (fun j _=>(i j).mul_const (A j))]
    simp only [integral_mul_const]
  have mg (x : Ω→Fin d→ℝ) (A : Fin d→Fin d→ℝ) (i:∀j l,Integrable (fun w=>x w j*x w l) μ) :
      (∫w,g x A w ∂μ)=∑j,∑l,(∫w,x w j*x w l ∂μ)*A j l := by
    unfold g
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun l _=>(i j l).mul_const (A j l)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum _ (fun l _=>(i j l).mul_const (A j l))]
    simp only [integral_mul_const]
  constructor
  · intro L
    let A := fun i=>L (U i)
    let B := fun i j=>L (S i j)
    let C := ∑i,∑j,(∫w,y w i*y w j ∂μ)*B i j
    have tr (w:Ω) : L ((liftedPair μ y z U S higher).u true w+(liftedPair μ y z U S higher).s true w) =
        f y A w+g y B w := by simp [liftedPair,f,g,A,B]
    have fa (w:Ω) : L ((liftedPair μ y z U S higher).u false w+(liftedPair μ y z U S higher).s false w) =
        f z A w+C := by simp [liftedPair,f,A,B,C]
    constructor
    · intro b
      cases b
      · simp_rw [fa];exact (fi z A fz).add (integrable_const C)
      · simp_rw [tr];exact (fi y A fy).add (gi y B qy)
    · simp_rw [tr,fa]
      rw [integral_add (fi y A fy) (gi y B qy),integral_add (fi z A fz) (integrable_const C),
        mf y A fy,mf z A fz,mg y B qy,integral_const,measureReal_univ_eq_one,one_smul]
      simp_rw [same1];rfl
  · intro L
    let A := fun i j=> L (U i) (U j)
    have tr (w:Ω) : L ((liftedPair μ y z U S higher).u true w) ((liftedPair μ y z U S higher).u true w)=g y A w :=
      expand_bilin L _ _
    have fa (w:Ω) : L ((liftedPair μ y z U S higher).u false w) ((liftedPair μ y z U S higher).u false w)=g z A w :=
      expand_bilin L _ _
    constructor
    · intro b;cases b
      · simp_rw [fa];exact gi z A qz
      · simp_rw [tr];exact gi y A qy
    · simp_rw [tr,fa,mg y A qy,mg z A qz,same2]
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.matched_lifted_pair
