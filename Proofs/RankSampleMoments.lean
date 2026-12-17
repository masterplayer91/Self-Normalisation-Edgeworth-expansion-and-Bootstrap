import EmpiricalRankCubic
import CorrectedPhysicalInputs
import OrdinaryFaceAlgebra
open Finset MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice.SampleMarks
open Experiments Specification

def ave {n:ℕ}(f:Fin n→ℝ):ℝ:=(∑i,f i)/(n:ℝ)
private theorem ave_sub {n:ℕ}(f g:Fin n→ℝ):ave (fun i=>f i-g i)=ave f-ave g:=by simp [ave,sum_sub_distrib,sub_div]
private theorem ave_add {n:ℕ}(f g:Fin n→ℝ):ave (fun i=>f i+g i)=ave f+ave g:=by simp [ave,sum_add_distrib,add_div]
private theorem ave_mul {n:ℕ}(c:ℝ)(f:Fin n→ℝ):ave (fun i=>c*f i)=c*ave f:=by simp [ave,←Finset.mul_sum,mul_div_assoc]
private theorem ave_const {n:ℕ}[NeZero n](c:ℝ):ave (fun _:Fin n=>c)=c:=by
  have h:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  simp [ave,h]

def mean {n p}(x:Rows n p)(j:Fin p):=ave (fun i=>x i j)
def m2 {n p}(x:Rows n p)(a b:Fin p):=ave (fun i=>x i a*x i b)
def m3 {n p}(x:Rows n p)(a b c:Fin p):=ave (fun i=>x i a*x i b*x i c)

theorem centered2 {n p:ℕ}[NeZero n](x:Rows n p)(a b:Fin p):
    m2 (centered x) a b=m2 x a b-mean x a*mean x b:=by
  let A:=mean x a;let B:=mean x b
  change ave (fun i=>(x i a-A)*(x i b-B))=_
  have e(i:Fin n):(x i a-A)*(x i b-B)=x i a*x i b-A*x i b-B*x i a+A*B:=by ring
  simp_rw [e]
  rw [ave_add,ave_sub,ave_sub,ave_mul,ave_mul,ave_const]
  dsimp only [A,B];change m2 x a b-mean x a*mean x b-mean x b*mean x a+_=_;ring

theorem centered3 {n p:ℕ}[NeZero n](x:Rows n p)(a b c:Fin p):
    m3 (centered x) a b c=m3 x a b c-
      (mean x a*m2 x b c+mean x b*m2 x a c+mean x c*m2 x a b)+2*mean x a*mean x b*mean x c:=by
  let A:=mean x a;let B:=mean x b;let C:=mean x c
  change ave (fun i=>(x i a-A)*(x i b-B)*(x i c-C))=_
  have e(i:Fin n):(x i a-A)*(x i b-B)*(x i c-C)=x i a*x i b*x i c-
      (A*(x i b*x i c)+B*(x i a*x i c)+C*(x i a*x i b))+
      (A*B*x i c+A*C*x i b+B*C*x i a)-A*B*C:=by ring
  simp_rw [e]
  simp only [ave_sub,ave_add,ave_mul,ave_const]
  dsimp only [A,B,C,mean,m2,m3];ring

end SelfNormalized.EmpiricalPrice.SampleMarks
