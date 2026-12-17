import SelfNormalized.Section818RealRow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

def moveFee (B:ℝ) (θ:Vec k) (t:ℝ) (J:Fin k→Fin p) (x y:Rows n p):=
  let a:=contour θ 0
  ∑i,entryFee B (zRow a J x i) (dRow a t J x i) (zRow a J y i) (dRow a t J y i)
def cubeRad (θ:Vec k) (t:ℝ) (J:Fin k→Fin p) (y:Rows n p):=
  let a:=contour θ 0
  ∑i,radius (zRow a J y i) (dRow a t J y i)^3

theorem wave_mid [NeZero n] (wgt:weightClass ν B) (bn:0≤B) (θ:Vec k) (t:ℝ)
    (J:Fin k→Fin p) (x y:Rows n p) :
    ‖wave ν (contour θ 0) t J x‖ ≤ exp (
      (quad (contour θ 0) t (raw J y)-quad (contour θ 0) t (outer (av J y))).re+
      rowPrice B*cubeRad θ t J y+moveFee B θ t J x y):=by
  let a:=contour θ 0
  let z:=zRow a J x
  let d:=dRow a t J x
  let u:=zRow a J y
  let v:=dRow a t J y
  have hz i:(u i).im=0:=by simp [u,zRow,linearWave,a,contour,waveArgument,Complex.im_sum]
  have hd i:(v i).im=0:=by
    simp [v,a,dRow,quadraticWave,contour,waveArgument,Complex.im_sum,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_im]
  let T i:=(core (u i) (v i)).re+rowPrice B*radius (u i) (v i)^3+
    entryFee B (z i) (d i) (u i) (v i)
  have ch i:=row_two (z:=z i) (d:=d i) wgt bn (hz i) (hd i)
  have h:‖wave ν (contour θ 0) t J x‖≤∏i,exp (T i):=by
    apply even_le <;>rw [norm_prod] <;> apply prod_le_prod (fun _ _=>norm_nonneg _)
    · exact fun i _=>(ch i).1
    · exact fun i _=>(ch i).2
  refine h.trans_eq ?_
  rw [←exp_sum]
  simp only [T,sum_add_distrib,←mul_sum,←Complex.re_sum,u,v,z,d,sum_core,a,cubeRad,moveFee]

theorem tilted_mgf [NeZero n] (wgt:weightClass ν B) (bn:0≤B) (θ:Vec k) (t:ℝ)
    (J:Fin k→Fin p) (x y:Rows n p) (R:Table k) (diag:∀i,R i i=1)
    {d:ℝ} (dn:0≤d) (bd:∀i j,|(raw J y-outer (av J y)-R) i j|≤d):
    ‖tangentCF ν (contour θ 0) t J x‖ ≤ exp (bil R θ θ/2) *
      exp (tangentRadius (contour θ 0) t ^2*d +rowPrice B*cubeRad θ t J y+moveFee B θ t J x y):=by
  let a:=contour θ 0
  have q:=(Complex.re_le_norm _).trans (quad_limit a t _ dn bd)
  rw [qsub,qsub] at q
  rw [tangent_eq,norm_mul,←fit_gaussian_real θ t R diag,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (wave_mid wgt bn θ t J x y).trans ?_
  rw [Complex.norm_exp,←exp_add,exp_le_exp]
  rw [Complex.sub_re] at q
  unfold a at q
  linarith only [q]

end OrdinaryWildThreeHalves.EvenFit
