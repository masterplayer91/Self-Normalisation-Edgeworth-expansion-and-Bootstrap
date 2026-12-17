import IndependentStructure
noncomputable section
namespace SelfNormalized.IndependentExpansion
open RectangleProduct Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-- The ordinary recursive product differential equals the usual sum over
all choices of the perturbed factor, even when some factors vanish. -/
theorem productLinear {p}(g c:Fin p→ℝ):linear g c (List.ofFn id)=
    ∑i,c i*∏j∈Finset.univ.erase i,g j:=by
  let f:=fun i (x:ℝ)=>g i+x*c i
  have hi (i):HasDerivAt (f i) (c i) 0:=by
    simpa [f] using ((hasDerivAt_id (0:ℝ)).mul_const (c i)).const_add (g i)
  have hp (J:List (Fin p)): HasDerivAt (fun x=>product (fun i=>f i x) J)
      (linear g c J) 0:=by
    induction J with
    | nil=>simpa [product,linear] using hasDerivAt_const (0:ℝ) (1:ℝ)
    | cons j J ih=>
      have e:product (fun i=>f i 0) J=product g J:=by simp [f]
      simpa only [product,linear,List.map_cons,List.prod_cons,f,zero_mul,add_zero,
        mul_comm (c j),add_comm,smul_eq_mul] using (hi j).mul ih
  have E: (fun x=>product (fun i=>f i x) (List.ofFn id))=(fun x=>∏j,f j x):=by
    ext x;simp [product,List.map_ofFn,Fin.prod_ofFn]
  have r:=hp (List.ofFn id)
  rw [E] at r
  have t:=HasDerivAt.finset_prod (u:=Finset.univ) (fun i _=>hi i)
  simpa [f,mul_comm,smul_eq_mul] using r.unique t

def skewFace (γ x:ℝ):ℝ:= γ*(1+2*x^2)*density x/6

theorem gaussianIicShift (a u:ℝ):gMass (Set.Iic a) u=face a u 0:=by
  have h:=gaussian_shift (I:=Set.Iic a) measurableSet_Iic u 0
  have e:back u (Set.Iic a)=Set.Iic (a-u):=by ext x;change x+u≤a ↔ x≤a-u; constructor <;> intro h <;> linarith
  simpa only [e,zero_add,gMass,face,add_zero,sqrt_one,mul_one,gaussianCdf] using h.symm

theorem iocShift (a b u:ℝ)(ab:a≤b):
    gMass (Set.Ioc a b) u=face b u 0-face a u 0:=by
  rw [←gaussianIicShift,←gaussianIicShift]
  change (gaussianReal u 1).real _=(gaussianReal u 1).real _-(gaussianReal u 1).real _
  have e:Set.Ioc a b=Set.Iic b\Set.Iic a:=by ext x;simp [and_comm]
  rw [e,measureReal_diff (Set.Iic_subset_Iic.mpr ab) measurableSet_Iic]

theorem iocSkew (γ a b:ℝ)(ab:a≤b):
    γ*(-gd (Set.Ioc a b) 3 0/3-gd (Set.Ioc a b) 1 0/2)=skewFace γ b-skewFace γ a:=by
  let f:=fun (a u:ℝ)=>face a u 0
  have cf (a:ℝ):ContDiff ℝ 3 (f a):=by
    have e:gMass (Set.Iic a)=f a:=funext (gaussianIicShift a)
    rw [←e]
    apply contDiff_of_differentiable_iteratedDeriv (n:=(3:ℕ∞))
    intro m _ x
    exact (gd_deriv (I:=Set.Iic a) measurableSet_Iic m x).differentiableAt
  have h: gMass (Set.Ioc a b)=fun u=>f b u-f a u:=funext fun u=>iocShift a b u ab
  have s3 (x:ℝ):iteratedDeriv 3 (f x) 0=(1-x^2)*density x:=by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Function.iterate_succ_apply',Function.iterate_zero_apply] using shift_third x
  have s1 (x:ℝ):iteratedDeriv 1 (f x) 0= -density x:=by simpa [f] using shift_derivative x 0
  have diff (k:ℕ)(kl:k≤3):gd (Set.Ioc a b) k 0=iteratedDeriv k (f b) 0-iteratedDeriv k (f a) 0:=by
    rw [gd,h];apply iteratedDeriv_sub
    · exact (cf b).contDiffAt.of_le (by exact_mod_cast kl)
    · exact (cf a).contDiffAt.of_le (by exact_mod_cast kl)
  rw [diff 3 le_rfl,diff 1 (by decide),s3,s3,s1,s1]
  unfold skewFace;ring

end SelfNormalized.IndependentExpansion
