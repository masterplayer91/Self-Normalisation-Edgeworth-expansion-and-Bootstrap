import SpectralTaylor
open MeasureTheory Set Filter Metric Finset Real
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def vecParam {p:ℕ}(J H:M p)(w:Vec p):Tilt p:=((fun i j=>(J i j-H i j)/2),
  fun i=>-((∑j,H i j*w j)+(∑j,w j*H j i))/2)
def vecWeight {p:ℕ}(H:M p)(w:Vec p):ℝ:=exp (-(bil H w w)/2)

theorem param_quadratic {p:ℕ}(J H:M p)(w x:Vec p):
    canonical x (vecParam J H w)=(bil J x x-bil H x x-bil H x w-bil H w x)/2:=by
  rw [canonical_apply]
  have M:bil (vecParam J H w).1 x x=(bil J x x-bil H x x)/2:=by
    unfold vecParam bil;rw [←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl;intro i _;rw [←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl;intro j _;ring
  have V:dotProduct (vecParam J H w).2 x=-(bil H x w+bil H w x)/2:=by
    have rev:bil H w x=∑i,∑j,w j*(H j i*x i):=Finset.sum_comm
    rw [rev];unfold vecParam bil dotProduct
    rw [←Finset.sum_add_distrib,←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl;intro i _
    simp only [Finset.sum_mul,Finset.mul_sum]
    ring_nf
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    ring_nf
    simp only [mul_comm,mul_left_comm,mul_assoc,add_comm]
  rw [M,V];ring

theorem vec_shape_translate {p:ℕ}(J H:M p)(w x:Vec p):
    shape H (x+w)=vecWeight H w*(shape J x*exp (canonical x (vecParam J H w))):=by
  have add:bil H (x+w) (x+w)=bil H x x+bil H x w+bil H w x+bil H w w:=by
    simp [bil,add_mul,mul_add,Finset.sum_add_distrib];ring
  unfold vecWeight shape;rw [←exp_add,←exp_add,param_quadratic,add];congr 1;ring

/-- A single Euclidean set is translated componentwise. The same chart is
valid for half-infinite rectangles and for arbitrary Borel sets. -/
def shiftedEvent {p:ℕ}(S:Set (Vec p))(q:Tilt p):ℝ:=
  (∫x in S,shape (Matrix.of q.1) (x+q.2))/(∫x,shape (Matrix.of q.1) (x+q.2))

theorem shifted_chart {p:ℕ}(J H:M p)(S:Set (Vec p))(u w:Vec p):
   shiftedEvent S (H,u+w)=tiltKernel J ((fun x:Vec p=>x-u) ⁻¹' S) (vecParam J H w)/tiltKernel J Set.univ (vecParam J H w):=by
  let V:=(fun x:Vec p=>x-u) ⁻¹' S
  have pre:(fun x:Vec p=>x+u) ⁻¹' V=S:=by ext x;simp [V]
  have tr(Q:Set (Vec p)):(∫x in (fun x:Vec p=>x+u) ⁻¹' Q,shape H ((x+u)+w))=(∫x in Q,shape H (x+w)):=
    (measurePreserving_add_right (volume:Measure (Vec p)) u).setIntegral_preimage_emb (Homeomorph.addRight u).measurableEmbedding (fun x:Vec p=>shape H (x+w)) Q
  have up:=tr V;rw [pre] at up
  have dn:=tr Set.univ;simp only [preimage_univ,setIntegral_univ] at dn
  unfold shiftedEvent;change (∫x in S,shape H (x+(u+w)))/(∫x,shape H (x+(u+w)))=_
  simp_rw [←add_assoc];rw [up,dn]
  simp_rw [vec_shape_translate J H w,integral_const_mul]
  simp only [tiltKernel,setIntegral_univ]
  exact mul_div_mul_left _ _ (exp_ne_zero _)

theorem shifted_smooth {p:ℕ}(J:M p)(S:Set (Vec p))(u:Vec p){l:ℝ}(lp:0<l)(low:∀x,l*qsize x≤bil J x x)(r:ℕ):
    ContDiffAt ℝ r (shiftedEvent S) (J,u):=by
  let V:=fun q:Tilt p=>vecParam J (Matrix.of q.1) (q.2-u)
  have v0:V (J,u)=0:=by ext <;> simp [V,vecParam]
  have ev(i j:Fin p):ContDiff ℝ r (fun q:Tilt p=>q.1 i j):=((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec p) i)).comp contDiff_fst
  have wc(i:Fin p):ContDiff ℝ r (fun q:Tilt p=>q.2 i-u i):=((contDiff_apply ℝ ℝ i).comp contDiff_snd).sub contDiff_const
  have vc:ContDiff ℝ r V:=by
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j;exact (contDiff_const.sub (ev i j)).div_const _
    · apply contDiff_pi.mpr;intro i
      exact (((ContDiff.sum fun j _=>(ev i j).mul (wc j)).add (ContDiff.sum fun j _=>(wc j).mul (ev j i))).neg).div_const _
  have h(T:Set (Vec p)):ContDiffAt ℝ r (fun q=>tiltKernel J T (V q)) (J,u):=by
    exact (v0 ▸ ((tilt_analytic J T lp low).contDiffAt (n:=r))).comp _ vc.contDiffAt
  have ne:tiltKernel J Set.univ (V (J,u))≠0:=by rw [v0];simp only [tiltKernel,map_zero,exp_zero,mul_one,setIntegral_univ];exact (integral_exp_pos (shape_int J lp low)).ne'
  let T:=(fun x:Vec p=>x-u) ⁻¹' S
  have e:shiftedEvent S=fun q=>tiltKernel J T (V q)/tiltKernel J Set.univ (V q):=by
    funext q;have b:=shifted_chart J (Matrix.of q.1) S u (q.2-u);rw [show u+(q.2-u)=q.2 by abel] at b;exact b
  rw [e];exact (h T).div (h _) ne

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.shifted_smooth
