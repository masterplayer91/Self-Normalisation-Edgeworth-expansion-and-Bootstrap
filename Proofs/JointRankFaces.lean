import GuardedRankCrossing
import FittedCubicParents
import CubeFourthFoldBudget
import RawUpperAffineCrossing
open MeasureTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalCube
variable {Ω:Type*}[MeasurableSpace Ω]

def fullFaceState {p n:ℕ}(h:ℝ)(X:Ω→Vec p)(a:ℝ)(w:Fin n→Ω):Whole p:=
  fixedFace p a h+faceLoad (h^2 • ∑i,faceCell false h (X (w i)))

def scoreGradient {p:ℕ}(flag:Bool)(j:Fin p)(μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ):Vec (faceCount p)→L[ℝ]ℝ:=
  (fderiv ℝ (correctedFace flag j) (populationFace μ X a h)).comp faceLoad

def fittedScore {p:ℕ}(flag:Bool)(μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ)(y:Ω):Vec p:=
  fun j=>X y j-h*scoreGradient flag j μ X a h (centeredFaceCell μ X h y)

def fittedCorner {p:ℕ}(flag:Bool)(μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ):Vec p:=
  fun j=>correctedFace flag j (populationFace μ X a h)

theorem state_glue {m l p:ℕ}(h:ℝ)(X:Ω→Vec p)(a:ℝ)(z:(Fin m→Ω)×(Fin l→Ω)):
    fullFaceState h X a (OrdinaryCLT.glue m l z)=foldFace false X a h z.1 z.2:=by
  have eq:(∑i,faceCell false h (X (OrdinaryCLT.glue m l z i)))=(∑i,faceCell false h (X (z.1 i)))+∑i,faceCell false h (X (z.2 i)):=by
    funext j;simp only [Pi.add_apply,Finset.sum_apply];exact OrdinaryCLT.sum_glue z (fun y=>faceCell false h (X y) j)
  simp only [fullFaceState,foldFace,eq]

def effectiveNumeratorCut {p n:ℕ}(h:ℝ)(x:Rows n p)(t:ℝ)(j:Fin p):ℝ:=
  if columnNorm x j=0 then (if 0≤t then 0 else -1) else h*columnNorm x j*t

theorem effective_cutoff_event {p n:ℕ}[NeZero p](h:ℝ)(hp:0<h)(x:Rows n p)(t:ℝ):
    maximum .upper x≤t ↔ ∀j,h*(∑i,x i j)≤effectiveNumeratorCut h x t j:=by
  rw [maximum_le_iff]
  apply forall_congr';intro j
  change (∑i,x i j)/columnNorm x j≤t ↔ _
  by_cases z:columnNorm x j=0
  · have sq0:(∑i,(x i j)^2)=0:=le_antisymm (Real.sqrt_eq_zero'.1 z) (sum_nonneg (fun _ _=>sq_nonneg _))
    have all(i:Fin n):x i j=0:=by
      have b:=single_le_sum (s:=univ) (f:=fun i:Fin n=>(x i j)^2) (fun v _=>sq_nonneg _) (mem_univ i)
      rw [sq0] at b;exact sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))
    simp only [all,z,div_zero,sum_const_zero,mul_zero,effectiveNumeratorCut,if_true]
    split <;>simp_all <;>constructor <;>intro v <;>linarith
  · have pos:0<columnNorm x j:=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm z)
    rw [div_le_iff₀ pos,effectiveNumeratorCut,if_neg z,show h*columnNorm x j*t=h*(t*columnNorm x j) by ring,mul_le_mul_left hp]

theorem joint_faces_bound {J:Type*}[Fintype J](μ:Measure Ω)[IsProbabilityMeasure μ](f g:J→Ω→ℝ)(a c:J→Ω→ℝ)
    (v:J→ℝ)(w:∀j,μ.real ({z|a j z<f j z}∆{z|c j z<g j z})≤v j):
    |μ.real {z|∀j,f j z≤a j z}-μ.real {z|∀j,g j z≤c j z}|≤∑j,v j:=by
  classical
  let E:={z|∀j,f j z≤a j z};let F:={z|∀j,g j z≤c j z}
  let B:=⋃j,({z|a j z<f j z}∆{z|c j z<g j z})
  have iff(z:Ω)(ok:z∉B): z∈E↔z∈F:=by
    apply forall_congr';intro j
    have no:z∉({z|a j z<f j z}∆{z|c j z<g j z}):=fun h=>ok (mem_iUnion.mpr ⟨j,h⟩)
    simp only [Set.mem_symmDiff,Set.mem_setOf_eq,not_lt] at no
    constructor <;>intro h <;>by_contra opp
    · exact no (Or.inr ⟨lt_of_not_ge opp,h⟩)
    · exact no (Or.inl ⟨lt_of_not_ge opp,h⟩)
  have ef:E⊆F∪B:=fun z e=>by by_cases b:z∈B;exact Or.inr b;exact Or.inl ((iff z b).mp e)
  have fe:F⊆E∪B:=fun z e=>by by_cases b:z∈B;exact Or.inr b;exact Or.inl ((iff z b).mpr e)
  have bb:μ.real B≤∑j,v j:=(measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun j _=>w j))
  have l:μ.real E≤μ.real F+μ.real B:=(measureReal_mono ef).trans (measureReal_union_le ..)
  have r:μ.real F≤μ.real E+μ.real B:=(measureReal_mono fe).trans (measureReal_union_le ..)
  change |μ.real E-μ.real F|≤_;exact abs_le.mpr ⟨by linarith only [r,bb],by linarith only [l,bb]⟩
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.effective_cutoff_event
#print axioms SelfNormalized.EmpiricalPrice.joint_faces_bound
