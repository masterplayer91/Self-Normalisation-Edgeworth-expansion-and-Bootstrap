import CubeCenteredMarks
import EmpiricalGaussianPrepivot
open Real MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CubeTensorMoments
open Experiments EmpiricalPrepivot
variable {n p:ℕ} [NeZero n]

def U (h:ℝ)(x:Rows n p)(a:Fin p):ℝ:=h*∑i,x i a
def V₂ (h:ℝ)(x:Rows n p)(a b:Fin p):ℝ:=h^2*∑i,x i a*x i b
def V₃ (h:ℝ)(x:Rows n p)(a b c:Fin p):ℝ:=h^3*∑i,x i a*x i b*x i c
def V₄ (h:ℝ)(x:Rows n p)(a b c d:Fin p):ℝ:=h^4*∑i,x i a*x i b*x i c*x i d

private theorem raw_means (h:ℝ)(x:Rows n p) (sc:(n:ℝ)*h^2=1):
    (∀i,mean x i=h*U h x i) ∧ (∀i j,m2 x i j=V₂ h x i j) ∧
    (∀i j k,h*m3 x i j k=V₃ h x i j k) ∧ (∀i j k l,h^2*m4 x i j k l=V₄ h x i j k l):=by
  have np:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have ea(f:Fin n→ℝ):ave f=h^2*∑i,f i:=by unfold ave;apply (div_eq_iff np).2;rw [mul_right_comm,mul_comm (h^2) (n:ℝ),sc,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · intro i;unfold mean U;rw [ea];ring
  · intro i j;exact ea _
  · intro i j k;unfold m3 V₃;rw [ea];ring
  · intro i j k l;unfold m4 V₄;rw [ea];ring

theorem physical2 (h:ℝ)(x:Rows n p)(sc:(n:ℝ)*h^2=1)(a b:Fin p):
    m2 (centered x) a b=V₂ h x a b-h^2*U h x a*U h x b:=by
  obtain ⟨i,ii,_,_⟩:=raw_means h x sc
  rw [centered2,ii,i,i];ring

theorem physical3 (h:ℝ)(x:Rows n p)(sc:(n:ℝ)*h^2=1)(a b c:Fin p):
    h*m3 (centered x) a b c=V₃ h x a b c-
      h^2*(U h x a*V₂ h x b c+U h x b*V₂ h x a c+U h x c*V₂ h x a b)+
      2*h^4*U h x a*U h x b*U h x c:=by
  obtain ⟨i,ii,iii,_⟩:=raw_means h x sc
  rw [centered3,←iii];simp_rw [i,ii];ring

theorem physical4 (h:ℝ)(x:Rows n p)(sc:(n:ℝ)*h^2=1)(a b c d:Fin p):
    let u:=U h x;let s:=V₂ h x;let v:=V₃ h x
    h^2*m4 (centered x) a b c d=V₄ h x a b c d-
      h^2*(u a*v b c d+u b*v a c d+u c*v a b d+u d*v a b c)+
      h^4*(u a*u b*s c d+u a*u c*s b d+u a*u d*s b c+u b*u c*s a d+u b*u d*s a c+u c*u d*s a b)-
      3*h^6*u a*u b*u c*u d:=by
  dsimp only
  obtain ⟨i,ii,iii,iv⟩:=raw_means h x sc
  rw [centered4,←iv];simp_rw [i,ii,←iii];ring

theorem neg_selected (x:Rows n p)(i:Fin n→Fin n):selected (-x) i = -selected x i:=by
  funext j c;change centered (-x) (i j) c=-(centered x (i j) c);rw [neg_centered];rfl

theorem neg_maximum [NeZero p](x:Rows n p):maximum .absolute (-x)=maximum .absolute x:=by
  have e(j:Fin p):component (-x) j = -component x j:=by
    simp [component,columnNorm,Finset.sum_neg_distrib,neg_div]
  simp only [maximum,coordScore,e,abs_neg]

theorem neg_empirical_rank [NeZero p](x:Rows n p):empiricalRank (-x)=empiricalRank x:=by
  classical
  simp only [empiricalRank,empirical,Set.mem_setOf_eq,neg_selected,neg_maximum]

theorem neg_prepivot [NeZero p](x:Rows n p)(a:ℝ):
    prepivot (-x) a ↔ prepivot x a:=by
  classical
  simp only [prepivot,neg_empirical_rank,empirical,Set.mem_setOf_eq,neg_selected]

end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.physical4
#print axioms SelfNormalized.CubeTensorMoments.neg_prepivot
