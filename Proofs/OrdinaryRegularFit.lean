import OrdinarySampleMarks
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalMoments

/-- All elementary good-event consequences at once.  The retained sample is
the original data, both raw and centered scatter have nonzero diagonal, the
actual standardized empirical row has a uniform scaling factor, and its
third-moment cost is controlled by the exact split widths. -/
theorem regular_fit {p m k:ℕ} [NeZero p] (P:RowLaw p)
    (std:standardRows P){M h r:ℝ}(hp:0<h)(hs:((m+k:ℕ):ℝ)*h^2=1)
    (rp:0<r)(rb:r≤1/32)(z:Rows m p×Rows k p)(good:z∉badFit P h r):
    let x:=glue m k z;let D:=foldWidth P h z.1+foldWidth P h z.2
    (∀i,mask h (x i)=x i) ∧ D<r ∧
    (∀i j,(rawSecond h x i j-correl P i j)^2≤2*D) ∧
    (∀i,rawMean h x i^2≤2*D) ∧
    (∀i j,|inSample x i j-correl P i j|≤sqrt (2*D)+2*D) ∧
    (∀i,1/4 ≤ inSample x i i ∧ 1/2≤rawSecond h x i i ∧ rawSecond h x i i≤2 ∧
      0<columnNorm x i ∧ |varianceScale x i|≤2) ∧
    h*(1+h^2*∑i,‖x i‖^3)≤D:=by
  intro x D
  have uu(i):mask h (x i)=x i:=Classical.byContradiction (fun ne=>good (Or.inl ⟨i,ne⟩))
  have small:D<r:=lt_of_not_ge (fun no=>good (Or.inr no))
  have mon(i j): (rawSecond h x i j-correl P i j)^2≤2*D:=by
    have b:= (sample_mark_id P hs z uu i j).1
    change rawSecond h x i j=_ at b;rw [b]
    have b1:= (fold_mark_dominates P hp z.1 i j).1
    have b2:= (fold_mark_dominates P hp z.2 i j).1
    dsimp only [D];nlinarith only [b1,b2,sq_nonneg (scatterMark P h i j z.1-scatterMark P h i j z.2)]
  have mean(i):rawMean h x i^2≤2*D:=by
    have b:rawMean h x i=_:=(sample_mark_id P hs z uu i i).2.1
    rw [b];have b1:= (fold_mark_dominates P hp z.1 i i).2.1
    have b2:= (fold_mark_dominates P hp z.2 i i).2.1
    dsimp only [D];nlinarith only [b1,b2,sq_nonneg (meanMark h i z.1-meanMark h i z.2)]
  have d0:0≤2*D:=(sq_nonneg _).trans (mean 0)
  have sqd:=sq_sqrt d0
  have maxdiff(i j):|rawSecond h x i j-correl P i j|≤sqrt (2*D):=by
    have a:=sqrt_le_sqrt (mon i j);rwa [sqrt_sq_eq_abs] at a
  have center(i j):|inSample x i j-correl P i j|≤sqrt (2*D)+2*D:=by
    rw [inSample_raw h hs,show rawSecond h x i j-rawMean h x i*rawMean h x j-correl P i j=
      (rawSecond h x i j-correl P i j)-rawMean h x i*rawMean h x j by ring]
    apply (abs_sub ..).trans;rw [abs_mul];apply add_le_add (maxdiff i j)
    have ms(j):|rawMean h x j|≤sqrt (2*D):=by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt (mean j)
    simpa only [←sq,sqd] using mul_le_mul (ms i) (ms j) (abs_nonneg _) (sqrt_nonneg _)
  refine ⟨uu,small,mon,mean,center,?_,?_⟩
  · intro i
    have sd:sqrt (2*D)≤1/4:=by
      nlinarith only [sqd,small,rb,sqrt_nonneg (2*D),sq_nonneg (sqrt (2*D)-1/4)]
    have c:=center i i;rw [(std i).2] at c
    have rr:=maxdiff i i;rw [(std i).2] at rr
    obtain ⟨cl,_⟩:=abs_le.mp c;obtain ⟨rl,rh⟩:=abs_le.mp rr
    have d1:1/4 ≤ inSample x i i:=by linarith only [cl,sd,small,rb]
    have d2:1/2≤rawSecond h x i i:=by linarith only [rl,sd]
    refine ⟨d1,d2,by linarith only [rh,sd],?_,?_⟩
    · have p:0<sqrt (rawSecond h x i i):=sqrt_pos.mpr (by linarith only [d2])
      rw [←rawSecond_norm x hp] at p;exact pos_of_mul_pos_right p hp.le
    · dsimp only [varianceScale];have s1:1/2≤sqrt (inSample x i i):=by
        calc (1:ℝ)/2=sqrt (1/4):=by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
             _≤_:=sqrt_le_sqrt d1
      have pp:0<sqrt (inSample x i i):=by linarith only [s1]
      rw [abs_of_nonneg (inv_nonneg.mpr pp.le),inv_eq_one_div,div_le_iff₀ pp];linarith only [s1]
  · have e:(h^2*∑i,‖x i‖^3)=_:=(sample_mark_id P hs z uu 0 0).2.2
    rw [e];have a:=(fold_mark_dominates P hp z.1 0 0).2.2
    have b:=(fold_mark_dominates P hp z.2 0 0).2.2
    dsimp only [D];linarith only [hp,a,b]

end SelfNormalized.OrdinaryCLT
