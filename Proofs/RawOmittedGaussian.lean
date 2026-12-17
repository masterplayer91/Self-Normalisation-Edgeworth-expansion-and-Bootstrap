import RawCubeCoefficient
import RowCoefficientScaling
import EmpiricalSixthCube

open MeasureTheory ProbabilityTheory Finset Real Set Metric Filter Matrix
open scoped Topology BigOperators ContDiff Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart CubeTensorMoments OperatorCylinder EmpiricalCalibration

/-- Physical probability after all but two rows have been replaced by matched Gaussian numerators
and deterministic variances. The omitted block's numerator has scale c and its scatter c². -/
def rawRemainingMass {p}(A:Mat p)(r c:ℝ)(x s y d:Vec p)(w:RowPlane):ℝ:=
  ((Measure.pi (fun _:Fin p=>gaussianReal 0 1)) {v:Vec p|
     ∀j, |c*(A.mulVec v j)+w.1*x j+w.2*y j|≤r*sqrt (c^2+w.1^2*s j+w.2^2*d j)}).toReal

def rowSource {p}(x s y d:Vec p)(w:RowPlane):Params p
 | .inl j=>w.1*x j+w.2*y j
 | .inr j=>w.1^2*s j+w.2^2*d j

theorem raw_remaining_actual {p}(A:Mat p)(r:ℝ){c:ℝ}(cp:0<c)(x s y d:Vec p)
    (sp:∀i,0≤s i)(dp:∀i,0≤d i)(w:RowPlane):
    rawRemainingMass A r c x s y d w =
      gaussianBoundary A (EmpiricalCube.cube r) (rowSource x s y d (w.1/c,w.2/c)):=by
  unfold rawRemainingMass gaussianBoundary
  congr 2;ext g
  apply forall_congr';intro i
  change |c* (A.mulVec g i)+w.1*x i+w.2*y i|≤r*sqrt (c^2+w.1^2*s i+w.2^2*d i) ↔
    |((∑j,A i j*g j)+(w.1/c*x i+w.2/c*y i))/sqrt (1+((w.1/c)^2*s i+(w.2/c)^2*d i))|≤r
  let v:=1+((w.1/c)^2*s i+(w.2/c)^2*d i)
  have vp:0<v:=by dsimp [v];have:=sp i;have:=dp i;positivity
  have rt:sqrt (c^2+w.1^2*s i+w.2^2*d i)=c*sqrt v:=by
    rw [show c^2+w.1^2*s i+w.2^2*d i=c^2*v by dsimp [v];field_simp;ring,sqrt_mul (sq_nonneg c),sqrt_sq cp.le]
  have num:c*(A.mulVec g i)+w.1*x i+w.2*y i=c*((∑j,A i j*g j)+(w.1/c*x i+w.2/c*y i)):=by
    change c*(∑j,A i j*g j)+_+_=_;field_simp;ring
  rw [rt,num,abs_mul,abs_of_pos cp,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr vp),mul_left_comm r c,mul_le_mul_iff_of_pos_left cp]

/-- Exact finite-n omission dependence. All mixed row derivatives differ from their unomitted
values by a scale depending only on the square root of the remaining Gaussian variance. -/
theorem raw_omission_coeff {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){r c:ℝ}
    (rp:0<r)(cp:0<c)(x s y d:Vec p)(sp:∀i,0≤s i)(dp:∀i,0≤d i)(i j:ℕ):
    rowCoefficient i j (rawRemainingMass A r c x s y d) = c⁻¹^i*c⁻¹^j*
      rowCoefficient i j (fun w=>gaussianBoundary A (EmpiricalCube.cube r) (rowSource x s y d w)):=by
  let F:=fun w=>gaussianBoundary A (EmpiricalCube.cube r) (rowSource x s y d w)
  have eq:rawRemainingMass A r c x s y d=fun w:RowPlane=>F (c⁻¹*w.1,c⁻¹*w.2):=by
    funext w;simpa [F,div_eq_inv_mul] using raw_remaining_actual A r cp x s y d sp dp w
  have ss:ContDiff ℝ (i+j:ℕ) (rowSource x s y d):=by
    apply contDiff_pi.mpr;intro a; cases a with
    | inl a=>exact (contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const)
    | inr a=>exact ((contDiff_fst.pow 2).mul contDiff_const).add ((contDiff_snd.pow 2).mul contDiff_const)
  let S:RowPlane→CubeJetDomain p:=fun w=>(((H:Entries p),r),rowSource x s y d w)
  have S0:S 0=(((H:Entries p),r),(0:Params p)):=by ext a <;> first | rfl | cases a <;> simp [S,rowSource]
  have sr:ContDiff ℝ (i+j:ℕ) S:=contDiff_const.prodMk ss
  have HS:ContDiffAt ℝ (i+j:ℕ) rawChart (S 0):=by rw [S0];exact raw_chart_smooth _ _ dh (by simp)
  have e(w:RowPlane):F w=rawChart (S w):=by
    apply (true_raw_mark A H iv dh rp [] (rowSource x s y d w) _)
    intro k;change 0<1+(w.1^2*s k+w.2^2*d k);have:=sp k;have:=dp k;positivity
  rw [eq]
  exact coefficient_rescale i j F ((HS.comp 0 sr.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall e)) _ _

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.raw_remaining_actual
#print axioms SelfNormalized.EmpiricalPrepivot.raw_omission_coeff
