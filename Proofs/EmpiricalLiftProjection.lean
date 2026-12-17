import Self_Normalized_Bootstrap
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalLiftProjection
open Specification Experiments

private def axis {p d:ℕ} (i:Fin p) (k:Fin (d+1)) : Fin p→Fin (d+1):=
  fun j=>if i=j then k else 0

private theorem weight {p d:ℕ} (i:Fin p) (k:Fin (d+1)):
    (∑j,(axis i k j:ℕ))=(k:ℕ):=by
  classical
  simp [axis,apply_ite]

private theorem axis_mem {p d:ℕ} (i:Fin p) (k:Fin (d+1)) (kp:0<(k:ℕ)):
    axis i k ∈ liftIndices p d := by
  classical
  simp [liftIndices,weight,(by omega : 1≤(k:ℕ)),(by omega : (k:ℕ)≤d)]

private theorem monoAxis {p d:ℕ} (k:Fin (d+1)) (kn:k≠0):
    Function.Injective (fun i:Fin p=>axis i k):=by
  intro i j eq
  by_contra ne
  have z:=congrFun eq i
  simp [axis,Ne.symm ne] at z
  exact kn z

private theorem poly_axis {p d:ℕ} (i:Fin p) (k:Fin (d+1)) (x:Fin p→ℝ):
    (∏j,(x j)^(axis i k j:ℕ))=(x i)^(k:ℕ):=by
  classical
  simp [axis,apply_ite,pow_ite]

/-- A monomial-lift Cramér gap at any degree d≥2 implies the projected
numerator/centered-square Cramér gap with the same radius and modulus.
The subtraction of one in each quadratic coordinate only contributes a phase. -/
theorem projected_of_lift {p d:ℕ} (P:RowLaw p) {b ρ:ℝ} (d2:2≤d)
    (gap:liftGap P d b ρ) (m:ℕ) : projectedGap P m b ρ:=by
  classical
  intro J _ _ u v rad
  let k1:Fin (d+1):=⟨1,by omega⟩
  let k2:Fin (d+1):=⟨2,by omega⟩
  let a:Fin p→(Fin p→Fin (d+1)):=fun i=>axis i k1
  let c:Fin p→(Fin p→Fin (d+1)):=fun i=>axis i k2
  have ai:Function.Injective a:=monoAxis _ (by intro h;have:=congrArg Fin.val h;change 1=0 at this;omega)
  have ci:Function.Injective c:=monoAxis _ (by intro h;have:=congrArg Fin.val h;change 2=0 at this;omega)
  have dis(i j:Fin p):a i≠c j:=by
    intro e
    have h:=congrArg (fun z:Fin p→Fin (d+1)=>∑k,(z k:ℕ)) e
    dsimp only [a,c] at h;rw [weight,weight] at h;change 1=2 at h;omega
  have am(i:Fin p):a i∈liftIndices p d:=axis_mem i _ (by decide:0<1)
  have cm(i:Fin p):c i∈liftIndices p d:=axis_mem i _ (by decide:0<2)
  let T: (Fin p→ℝ)→(Fin p→ℝ)→(Fin p→Fin (d+1))→ℝ:=fun U V e=>
    (∑i∈J,if a i=e then U i else 0)+(∑i∈J,if c i=e then V i else 0)
  have ea(U V:Fin p→ℝ)(i:Fin p)(hi:i∈J):T U V (a i)=U i:=by
    simp [T,ai.eq_iff,hi,fun k=>(dis i k).symm]
  have ec(U V:Fin p→ℝ)(i:Fin p)(hi:i∈J):T U V (c i)=V i:=by
    simp [T,ci.eq_iff,hi,dis]
  have ez(U V:Fin p→ℝ)(e:Fin p→Fin (d+1))(aa:∀i∈J,a i≠e)(cc:∀i∈J,c i≠e):T U V e=0:=by
    dsimp [T]
    rw [sum_eq_zero (fun i hi=>if_neg (aa i hi)),sum_eq_zero (fun i hi=>if_neg (cc i hi))];ring
  have push(U V:Fin p→ℝ)(f:(Fin p→Fin (d+1))→ℝ):
      ∑ e∈liftIndices p d,T U V e*f e=(∑i∈J,U i*f (a i))+(∑i∈J,V i*f (c i)):=by
    simp only [T,add_mul,sum_mul,ite_mul,zero_mul,sum_add_distrib]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl;intro i _;simp [am i]
    · rw [sum_comm]
      apply sum_congr rfl;intro i _;simp [cm i]
  have sq(e:Fin p→Fin (d+1)):(T u v e)^2=T (fun i=>(u i)^2) (fun i=>(v i)^2) e:=by
    by_cases h:∃i∈J,a i=e
    · obtain ⟨i,hi,rfl⟩:=h;rw [ea _ _ _ hi,ea _ _ _ hi]
    by_cases hh:∃i∈J,c i=e
    · obtain ⟨i,hi,rfl⟩:=hh;rw [ec _ _ _ hi,ec _ _ _ hi]
    push_neg at h hh
    rw [ez _ _ _ h hh,ez _ _ _ h hh];ring
  have norm: b^2≤∑e∈liftIndices p d,(T u v e)^2:=by
    simp only [sq]
    have z:=push (fun i=>(u i)^2) (fun i=>(v i)^2) (fun _=>1)
    simp only [mul_one] at z
    rw [z,←sum_add_distrib];exact rad
  have h:=gap (T u v) norm
  let S:=(∑j∈J,v j)
  let f: (Fin p→ℝ)→ℝ:=fun x=>∑e∈liftIndices p d,T u v e*(∏j,(x j)^(e j:ℕ))
  have phase(x:Fin p→ℝ):(∑j∈J,(u j*x j+v j*((x j)^2-1)))=f x-S:=by
    dsimp only [f,S];rw [push]
    simp only [a,c,poly_axis,k1,k2,pow_one]
    simp only [mul_sub,mul_one,sum_add_distrib,sum_sub_distrib];ring
  have point(x:Fin p→ℝ):Complex.exp (Complex.I*((∑j∈J,(u j*x j+v j*((x j)^2-1))):ℝ))=
       Complex.exp ((-S:ℝ)*Complex.I)*Complex.exp (Complex.I*(f x:ℂ)):=by
    rw [phase,←Complex.exp_add];congr 1;push_cast;ring
  simp only [point,integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact h
end SelfNormalized.EmpiricalLiftProjection
#print axioms SelfNormalized.EmpiricalLiftProjection.projected_of_lift
