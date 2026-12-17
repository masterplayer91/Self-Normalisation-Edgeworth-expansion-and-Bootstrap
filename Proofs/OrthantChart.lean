import PrecisionTilt
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def param {p:ℕ}(J H:M p)(d:ℝ):Tilt p:=
  ((fun i j=>(J i j-H i j)/2),fun i=>-(d/2)*((∑j,H i j)+(∑j,H j i)))
def transWeight {p:ℕ}(H:M p)(d:ℝ):ℝ:=exp (-(d^2/2)*(∑i,∑j,H i j))
def ortCdf {p:ℕ}(q:Entries p×ℝ):ℝ:=(∫x in testSet false q.2,shape (Matrix.of q.1) x)/(∫x,shape (Matrix.of q.1) x)

theorem shape_translate {p:ℕ}(J H:M p)(d:ℝ)(x:Vec p):
  shape H (x+(fun _=>d))=transWeight H d*(shape J x*exp (canonical x (param J H d))):=by
  unfold transWeight shape;rw [←exp_add,←exp_add,canonical_apply];congr 1
  unfold bil dotProduct param
  simp only [Pi.add_apply,neg_div,←Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  have sw:(∑i,∑j,H j i*x i)=(∑i,∑j,H i j*x j):=Finset.sum_comm
  ring_nf
  simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  ring_nf
  simp only [←Finset.sum_mul]
  ring_nf
  have a:(∑i,(∑j,d*H i j)*x i)=∑i,∑j,d*x i*H i j:=by simp only [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have b:(∑i,(∑j,d*H j i)*x i)=∑i,∑j,d*H i j*x j:=by simp only [Finset.sum_mul];exact Finset.sum_comm
  rw [a,b];ring

theorem chart_ratio {p:ℕ}(J H:M p)(z d:ℝ):
    ortCdf (H,z+d)=tiltKernel J (testSet false z) (param J H d)/tiltKernel J Set.univ (param J H d):=by
  let w:Vec p:=fun _=>d
  have pre:(fun x:Vec p=>x+w) ⁻¹' testSet false (z+d)=testSet false z:=by
    ext x;simp [testSet,w]
  have shift (S:Set (Vec p)): (∫x in (fun x:Vec p=>x+w) ⁻¹' S, shape H (x+w))=∫x in S,shape H x:=
    (measurePreserving_add_right (volume:Measure (Vec p)) w).setIntegral_preimage_emb (Homeomorph.addRight w).measurableEmbedding _ _
  have up:=shift (testSet false (z+d));rw [pre] at up
  have dn:=shift Set.univ;simp only [preimage_univ,setIntegral_univ] at dn
  unfold ortCdf;change (∫x in testSet false (z+d),shape H x)/(∫x,shape H x)=_
  rw [←up,←dn]
  have eq(x:Vec p):shape H (x+w)=transWeight H d*(shape J x*exp (canonical x (param J H d))):=shape_translate J H d x
  simp_rw [eq]
  rw [integral_const_mul,integral_const_mul]
  simp only [tiltKernel,setIntegral_univ]
  exact mul_div_mul_left _ _ (exp_ne_zero _)

theorem ortCdf_smooth {p:ℕ}(J:M p)(z:ℝ){l:ℝ}(lp:0<l)(low:∀x,l*qsize x≤bil J x x)(r:ℕ):
  ContDiffAt ℝ r (ortCdf (p:=p)) (J,z):=by
  let V:=fun q:Entries p×ℝ=>param J (Matrix.of q.1) (q.2-z)
  have v0:V (J,z)=0:=by ext <;> simp [V,param]
  have ev(i j:Fin p):ContDiff ℝ r (fun q:Entries p×ℝ=>q.1 i j):=((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec p) i)).comp contDiff_fst
  have vc:ContDiff ℝ r V:=by
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
      change ContDiff ℝ r (fun q:Entries p×ℝ=>(J i j-q.1 i j)/2)
      exact (contDiff_const.sub (ev i j)).div_const _
    · apply contDiff_pi.mpr;intro i
      change ContDiff ℝ r (fun q:Entries p×ℝ=>-((q.2-z)/2)*((∑j,q.1 i j)+(∑j,q.1 j i)))
      exact (((contDiff_snd.sub contDiff_const).div_const _).neg).mul ((ContDiff.sum fun j _=>ev i j).add (ContDiff.sum fun j _=>ev j i))
  have h(S:Set (Vec p)):ContDiffAt ℝ r (fun q=>tiltKernel J S (V q)) (J,z):=by
    have an:= (tilt_analytic J S lp low).contDiffAt (n:=r)
    exact (v0 ▸ an).comp _ vc.contDiffAt
  have den:tiltKernel J Set.univ (V (J,z))≠0:=by
    rw [v0];simp only [tiltKernel,map_zero,exp_zero,mul_one,setIntegral_univ]
    exact (integral_exp_pos (shape_int J lp low)).ne'
  have eq:ortCdf (p:=p) = fun q=>tiltKernel J (testSet false z) (V q)/tiltKernel J Set.univ (V q):=by
    funext q;have b:=chart_ratio J (Matrix.of q.1) z (q.2-z);rw [show z+(q.2-z)=q.2 by ring] at b;exact b
  rw [eq];exact (h _).div (h _) den

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.ortCdf_smooth
