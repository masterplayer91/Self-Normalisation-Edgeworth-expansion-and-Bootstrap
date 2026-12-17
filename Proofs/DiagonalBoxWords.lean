import PriceVariation
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification GrowingGaussian EmpiricalPrice
variable {p:ℕ}
def divideBy (d:Vec p)(x:Vec p):Vec p:=fun i=>x i/d i
def scaleFactor (d:Vec p)(A:M p):M p:=Matrix.diagonal d*A
def wordFactor (d:Vec p)(w:List (Fin p)):ℝ:=(w.map (fun i=>(d i)⁻¹)).prod

theorem scale_direction (f:ℝ→ℝ){c:ℝ}(cp:c≠0):
    deriv (fun x=>f (x/c)) 0=c⁻¹*deriv f 0:=by
  by_cases h:DifferentiableAt ℝ f 0
  · have cv:HasDerivAt (fun x:ℝ=>x/c) c⁻¹ 0:=by simpa using (hasDerivAt_id (0:ℝ)).div_const c
    have hf:HasDerivAt f (deriv f 0) ((0:ℝ)/c):=by simpa only [zero_div] using h.hasDerivAt
    simpa only [Function.comp_def,mul_comm] using (hf.comp (0:ℝ) cv).deriv
  · have hn:¬DifferentiableAt ℝ (fun x=>f (x/c)) 0:=by
      intro g;apply h
      let j:=fun x:ℝ=>x*c
      have gj:DifferentiableAt ℝ (fun x=>f (x/c)) (j 0):=by simpa only [j,zero_mul] using g
      have dj:DifferentiableAt ℝ j 0:=differentiableAt_id.mul_const c
      simpa only [Function.comp_def,j,mul_div_cancel_right₀ _ cp] using gj.comp (0:ℝ) dj
    rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt h,mul_zero]

theorem word_diagonal (f:Vec p→ℝ)(d:Vec p)(nz:∀j,d j≠0)(w:List (Fin p))(v:Vec p):
    ddWord (fun u=>f (divideBy d u)) w v=wordFactor d w*ddWord f w (divideBy d v):=by
  induction w generalizing v with
  | nil=>simp [ddWord,wordFactor]
  | cons j w ih=>
    have pert(t):divideBy d (perturb v j t)=perturb (divideBy d v) j (t/d j):=by
      ext i;by_cases eq:i=j
      · subst i;simp [divideBy,perturb,add_div]
      · simp [divideBy,perturb,Function.update_of_ne eq]
    change deriv (fun t=>ddWord _ w (perturb v j t)) 0=_
    simp_rw [ih,pert]
    rw [deriv_const_mul_field]
    have e:=scale_direction (fun t=>ddWord f w (perturb (divideBy d v) j t)) (nz j)
    simp only at e;rw [e]
    simp only [ddWord,wordFactor,List.map_cons,List.prod_cons];ring

theorem scale_box (A:M p)(d:Vec p)(dp:∀j,0<d j)(I:Fin p→Set ℝ)(u:Vec p):
    factorBox (scaleFactor d A) (fun i=>(fun t:ℝ=>t/d i) ⁻¹' I i) u=factorBox A I (divideBy d u):=by
  unfold factorBox;congr 1;ext x;apply forall_congr';intro j
  change (((scaleFactor d A).mulVec x j+u j)/d j∈I j) ↔ _
  have mv:(scaleFactor d A).mulVec x j=d j*A.mulVec x j:=by simp [scaleFactor,Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,←Matrix.mulVec_mulVec]
  rw [mv,add_div,mul_div_cancel_left₀ _ (dp j).ne'];rfl

theorem box_word_diagonal (A:M p)(d:Vec p)(dp:∀j,0<d j)(I:Fin p→Set ℝ)(w:List (Fin p))(u:Vec p):
    ddWord (factorBox (scaleFactor d A) (fun i=>(fun t:ℝ=>t/d i) ⁻¹' I i)) w u=
    wordFactor d w*ddWord (factorBox A I) w (divideBy d u):=by
  rw [show factorBox (scaleFactor d A) (fun i=>(fun t:ℝ=>t/d i) ⁻¹' I i)=_ from funext (scale_box A d dp I)]
  exact word_diagonal _ d (fun j=>(dp j).ne') w u

theorem scaled_box_corner (A:M p)(d:Vec p)(dp:∀j,0<d j)(t:Vec p)(w:List (Fin p)):
    ddWord (factorBox (scaleFactor d A) (fun j=>Iic (d j*t j))) w 0=
    wordFactor d w*ddWord (factorBox A (fun j=>Iic (t j))) w 0:=by
  have pr(j):(fun s:ℝ=>s/d j) ⁻¹' Iic (t j)=Iic (d j*t j):=by ext s;change s/d j≤t j ↔ _;rw [div_le_iff₀ (dp j),mul_comm];rfl
  simpa only [pr,show divideBy d 0=0 by ext j;change (0:ℝ)/d j=0;exact zero_div _] using box_word_diagonal A d dp (fun j=>Iic (t j)) w 0

theorem cubic_word_scale (A:M p)(d:Vec p)(dp:∀j,0<d j)(t:Vec p)(i j k:Fin p)(T:ℝ):
    (d i*d j*d k*T)*ddWord (factorBox (scaleFactor d A) (fun l=>Iic (d l*t l))) [i,j,k] 0=
    T*ddWord (factorBox A (fun l=>Iic (t l))) [i,j,k] 0:=by
  rw [scaled_box_corner A d dp];simp [wordFactor];field_simp [(dp i).ne',(dp j).ne',(dp k).ne'] <;>ring
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.cubic_word_scale
