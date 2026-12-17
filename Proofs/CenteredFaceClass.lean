import CenteredRowExperiments
import GaussianFaceRate
import PrimitiveBerryEsseen
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification OrdinaryCLT EmpiricalOrdinary EmpiricalGaussian
/-- Uniform input class for the law of the centered masked face row. The
class is independent of the threshold coefficient array and of n. -/
theorem centered_face_class (p:ℕ)[NeZero p]{κ K M B:ℝ}(kp:0<κ)(mp:0≤M)(bp:0≤B):
    ∃J W:ℝ,0≤J ∧ 0<W ∧ ∀(P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ K→
    ∀(L:Fin p→Fin p→Fin p→ℝ),(∀j i k,|L j i k|≤B)→∀{h:ℝ},0<h→h≤1→
    let μ:=(P:Measure (Vec p));let Y:=faceRow P L h;let b:=fun j=>∫x,Y x j ∂μ
    let Q:=centeredLaw (P:Measure (Vec p)) Y (faceRow_meas P L h) b
    (∀j,(∫z:Vec p,z j ∂(Q:Measure (Vec p)))=0) ∧ momentBound Q 3 J ∧
    (∀i j,correl Q i j=∫x,(Y x i-b i)*(Y x j-b j) ∂μ) ∧
    (h*W≤κ/2 → spectralBounds Q (κ/2) (K+κ/2)):=by
  let m:ℝ:=(p:ℝ)*M;let a:ℝ:=(p:ℝ)^2*B;let V:=1+a;let D:=m*V
  let T:=(1+4*a+4*a^2)*(1+m)+D^2
  let J:=4*(4*V^3*(1+m)+D^3)
  have ap:0≤a:=by dsimp only [a];positivity
  have m0:0≤m:=by dsimp only [m];positivity
  have dp:0≤D:=by dsimp only [D,V];positivity
  have tp:0≤T:=by dsimp only [T];positivity
  refine ⟨J,1+p*T,by dsimp only [J,V];positivity,by positivity,?_⟩
  intro P std mom spec L bound h hp h1 μ Y b Q
  have orig:=faceRow_centered P std mom hp h1 L bp bound
  let d:=h^2*m*V
  have e:d=h^2*D:=by dsimp only [d,D];ring
  have dr:d≤D:=by rw [e];nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le h1 (n:=2)) dp]
  have dz:0≤d:=by rw [e];positivity
  have eq:=centeredLaw_inputs μ Y (faceRow_meas P L h) b (fun i=>(orig.2 i).2.1)
    (J:=J) (fun i=>⟨(orig.2 i).2.2.2.1,((orig.2 i).2.2.2.2).trans (by
      change 4*(4*V^3*(1+m)+d^3)≤4*(4*V^3*(1+m)+D^3);gcongr)⟩)
  refine ⟨eq.1,eq.2.1,eq.2.2,?_⟩
  intro small
  have ds:d^2≤h*D^2:=by
    rw [e,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have x:h^2≤h:=by nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le]
    have xx:0≤h^2:=sq_nonneg _
    exact (pow_le_pow_left₀ xx x 2).trans x
  have diff(i j):|correl Q i j-correl P i j|≤h*T:=by
    rw [eq.2.2];apply (orig.1 i j).trans
    change h*(1+4*a+4*a^2)*(1+m)+d^2≤h*T
    dsimp only [T];nlinarith only [ds]
  have scale:(p:ℝ)*(h*T)≤κ/2:=by nlinarith only [small,hp.le]
  intro x
  let u:=EmpiricalReservoir.energy x
  have up:0≤u:=sum_nonneg (fun i _=>sq_nonneg _)
  have delta:=EmpiricalReservoir.form_dev (correl Q) (correl P) x (e:=h*T) (mul_nonneg hp.le tp) diff
  have bnd:=spec x
  change κ*u≤EmpiricalReservoir.form (correl P) x ∧ EmpiricalReservoir.form (correl P) x≤K*u at bnd
  change (κ/2)*u≤EmpiricalReservoir.form (correl Q) x ∧ EmpiricalReservoir.form (correl Q) x≤(K+κ/2)*u
  change |EmpiricalReservoir.form (correl Q) x-EmpiricalReservoir.form (correl P) x|≤(p:ℝ)*(h*T)*u at delta
  have de:=abs_le.1 (delta.trans (mul_le_mul_of_nonneg_right scale up))
  have lower:κ*u-(κ/2)*u≤EmpiricalReservoir.form (correl Q) x:=by linarith only [bnd.1,de.1]
  have upper:EmpiricalReservoir.form (correl Q) x≤K*u+(κ/2)*u:=by linarith only [bnd.2,de.2]
  constructor
  · exact (show (κ/2)*u=κ*u-(κ/2)*u by ring).le.trans lower
  · simpa only [add_mul] using upper
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.centered_face_class
