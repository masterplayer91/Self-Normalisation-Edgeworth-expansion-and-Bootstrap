import ActualGaussianFittedFace
import LocalFittedCrossing
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart ShiftedInversion

abbrev MarkIndex (p:ℕ):=(Fin p×Fin p)⊕Fin p
abbrev numMarks (p:ℕ):=Fintype.card (MarkIndex p)
def slot (p:ℕ):MarkIndex p≃Fin (numMarks p):=Fintype.equivFin _

def unpackMat {p:ℕ}(v:V (numMarks p)):Entries p:=fun i j=>v (slot p (.inl (i,j)))
def unpackVec {p:ℕ}(v:V (numMarks p)):Vec p:=fun i=>v (slot p (.inr i))

def markRows {Ω p}(X:Ω→Vec p)(S:Entries p)(x:Ω):V (numMarks p):=fun j=>
    match (slot p).symm j with
    | .inl (i,k)=>X x i*X x k-S i k
    | .inr i=>X x i

theorem rawMark_meas {Ω p}[MeasurableSpace Ω](X:Ω→Vec p)(S:Entries p)(xm:Measurable X):Measurable (markRows X S):=by
  apply measurable_pi_lambda;intro j
  simp only [markRows];split <;>fun_prop

private instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv:=by
    apply (ENNReal.toReal_eq_toReal (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)];norm_num

theorem squareMark_i {Ω p}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→Vec p)(S:Entries p)(xm:Measurable X)(x4:∀i,MemLp (fun x=>X x i) 4 μ)
    (ex:∀i,∫x,X x i ∂μ=0)(es:∀i j,∫x,X x i*X x j ∂μ=S i j):
    (∀i,MemLp (fun x=>markRows X S x i) 2 μ) ∧ (∀i,∫x,markRows X S x i ∂μ=0):=by
  constructor
  · intro i;unfold markRows
    cases eq:(slot p).symm i with
    | inr j=>exact (x4 j).mono_exponent (by norm_num)
    | inl w=>
      exact ((x4 w.2).mul' (x4 w.1)).sub (memLp_const _)
  · intro i;unfold markRows
    cases eq:(slot p).symm i with
    | inr j=>exact ex j
    | inl w=>
      have ii:MemLp (fun x=>X x w.1*X x w.2) 2 μ:=(x4 w.2).mul' (x4 w.1)
      rw [integral_sub (ii.integrable (by norm_num)) (integrable_const _),es];simp

theorem unpack_norm {p:ℕ}(v:V (numMarks p)):
    ‖((unpackMat v,unpackVec v,0):FaceSpace p)‖^2≤∑j,(v j)^2:=by
  let e:=∑j,(v j)^2
  have ep:0≤e:=sum_nonneg (fun j _=>sq_nonneg _)
  have b(i:Fin (numMarks p)):‖v i‖≤sqrt e:=by
    apply le_sqrt_of_sq_le;rw [Real.norm_eq_abs,sq_abs];exact single_le_sum (fun j _=>sq_nonneg (v j)) (mem_univ i)
  have u:‖@unpackMat p v‖≤sqrt e:=(pi_norm_le_iff_of_nonneg (sqrt_nonneg e)).2 (fun i=>(pi_norm_le_iff_of_nonneg (sqrt_nonneg e)).2 (fun j=>b _))
  have z:‖@unpackVec p v‖≤sqrt e:=(pi_norm_le_iff_of_nonneg (sqrt_nonneg e)).2 (fun i=>b _)
  have nm:‖((unpackMat v,unpackVec v,0):FaceSpace p)‖≤sqrt e:=by
    simp only [Prod.norm_def,norm_zero,max_le_iff];exact ⟨u,z,sqrt_nonneg _⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) nm 2).trans_eq (sq_sqrt ep)

def squarePart {p:ℕ}(v:V (numMarks p)):FaceSpace p:=(unpackMat v,0,0)

theorem squarePart_sum {Ω:Type*}{p m:ℕ}(x:Fin m→Ω)(h:ℝ)(Y:Ω→V (numMarks p)):
    squarePart (blockMark h Y x)=h^2 • ∑i,squarePart (Y (x i)):=by
  ext i j <;>simp [squarePart,unpackMat,blockMark,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum,smul_eq_mul]

theorem affine_block_algebra {Ω:Type*}{p m l:ℕ}(h sg:ℝ)(U:Ω→ℝ)(Y:Ω→V (numMarks p))
    (L:FaceSpace p→L[ℝ]ℝ)(x:Fin m→Ω)(y:Fin l→Ω):
    let q:=blockMark h Y x+blockMark h Y y
    let f:=fun z=>sg*U z-h*L (squarePart (Y z))
    h*(∑i,f (x i))+h*(∑i,f (y i))=
      h*(∑i,sg*U (x i))+h*(∑i,sg*U (y i))-L (unpackMat q,0,0):=by
  intro q f
  have add:squarePart q=squarePart (blockMark h Y x)+squarePart (blockMark h Y y):=by ext <;>simp [q,squarePart,unpackMat]
  change _=_-L (squarePart q)
  rw [add,map_add,squarePart_sum,squarePart_sum,map_smul,map_smul,map_sum,map_sum]
  simp only [f,Finset.sum_sub_distrib,←Finset.mul_sum,smul_eq_mul];ring

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.affine_block_algebra
