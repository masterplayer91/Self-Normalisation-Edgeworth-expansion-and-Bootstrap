import SelfNormalized.Section838FouEnvelope
import SelfNormalized.Section838FouDesign
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

open Trilinear (cubicResponse centeredCDF)
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

theorem proj_im (θ y:Vec k) (i:Fin n) :
    (zRow (contour θ y) J x i).im=project (centeredDesign J x) y i:=by
  simp [zRow,linearWave,contour,Complex.im_sum,Complex.mul_im,project,mul_comm]

theorem tilt_eq (θ y:Vec k) (i:Fin n) (w:ℝ) :
    realTilt (zRow (contour θ y) J x i) (dRow (contour θ y) t J x i)
      (quadCoeff P F x r α (contour θ y) i) (cubeCoeff P F x r α (contour θ y) i) w =
    rowTilt P F J x t r α θ i w:=by
  have e:(∑j,θ j*centeredDesign J x i j)*w-
      (∑j,θ j*t/2*(centeredDesign J x i j)^2)*w^2=
      w*project (centeredDesign J x)
        (fun j=>θ j*(1-t/2*w*centeredDesign J x i j)) i:=by
    unfold project
    rw [sum_mul,sum_mul,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp [realTilt,zRow,dRow,contour,linearWave,quadraticWave,quadCoeff,cubeCoeff,rowTilt,
    Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,←Complex.ofReal_pow]
  first | rw [e]; ring | linarith only [e]

def chargeAt (θ:Vec k) (ν:ProbabilityMeasure ℝ) :=
  let a:=contour θ 0
  ‖Complex.exp (correction a t)‖*∏i,envelope ν (zRow a J x i) (dRow a t J x i)
    (quadCoeff P F x r α a i) (cubeCoeff P F x r α a i)

/-- Damping of the full signed product remainder. Only the design and the
existing fee bounds enter, and θ and y can be recomputed from the sample. -/
theorem signed_decay (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (bn:0≤B) (hp:1≤H)
    (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (he:energy θ≤k*H^2)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16)
    (mm:Matches ν) (y:Vec k) :
    let a:=contour θ y
    ‖trialCF P F J x t r α a ν-proxyCF P F J x t r α a ν‖ ≤
    chargeAt P F J x t r α θ ν*
      exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2))*bill P F J x t r α a B:=by
  intro a
  refine (trial_estimate P F J x t r α a wt bn mm).1.trans
    (mul_le_mul_of_nonneg_right ?_ (bill_nn ..))
  let b:=contour θ 0
  let f:=fun i=>mass ν (zRow a J x i) (dRow a t J x i)
    (quadCoeff P F x r α a i) (cubeCoeff P F x r α a i)
  let u:=fun i=>envelope ν (zRow b J x i) (dRow b t J x i)
    (quadCoeff P F x r α b i) (cubeCoeff P F x r α b i)
  have en (i:Fin n):envelope ν (zRow a J x i) (dRow a t J x i)
      (quadCoeff P F x r α a i) (cubeCoeff P F x r α a i) = u i:=by
    simp [a,b,u,envelope,amplitude,realTilt,zRow,dRow,contour,linearWave,quadraticWave,
      quadCoeff,cubeCoeff,Complex.re_sum,Complex.mul_re,Complex.mul_im,
      Complex.div_ofNat_re,←Complex.ofReal_pow]
  have d (i:Fin n) : f i≤u i*exp (-(friction c)*min 1 ((project (centeredDesign J x) y i)^2)):=by
    rw [←en,←proj_im J x θ y i]
    refine damped_mass wt gap _ _ _ _ ?_
    intro w hw
    dsimp only [a]
    rw [tilt_eq]
    exact rowTilt_cap P F J x t r α bn hp g tp ts θ th he rs i w hw
  have corr:‖Complex.exp (correction a t)‖=‖Complex.exp (correction b t)‖:=by
    simp [a,b,Complex.norm_exp,correction,contour,Complex.re_sum,Complex.mul_re,Complex.div_ofNat_re]
  change ‖Complex.exp (correction a t)‖*(∏i,f i)≤(‖Complex.exp (correction b t)‖*(∏i,u i))*_
  rw [corr,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have fn(i:Fin n):0≤f i:=(norm_nonneg _).trans (le_max_right ..)
  refine (prod_le_prod (fun i _=>fn i) (fun i _=>d i)).trans ?_
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun i _=>(envelope_pos ..).le)
  have eq:fitDecay (exp (-2)*c) κ=friction c*(κ/8):=by
    unfold fitDecay decay friction
    rw [←mul_assoc,←Real.exp_add]
    norm_num
  rw [eq,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (energy_cap g tp y) (by unfold friction;positivity)

def rawMass (θ:Vec k):=
  let a:=contour θ 0
  ‖Complex.exp (correction a t)‖*‖Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))‖

theorem chargeAt_bound (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (θ:Vec k) (sm:bill P F J x t r α (contour θ 0) B≤1/16):
    chargeAt P F J x t r α θ ν ≤ 2*rawMass J x t θ:=by
  let a:=contour θ 0
  have z(i:Fin n):(zRow a J x i).im=0:=by
    rw [proj_im];simp [project]
  have d(i:Fin n):(dRow a t J x i).im=0:=by
    simp [a,dRow,quadraticWave,contour,Complex.im_sum,Complex.mul_im,
      ←Complex.ofReal_pow,Complex.div_ofNat_im]
  have h(i:Fin n):(quadCoeff P F x r α a i).im=0:=by
    simp [a,quadCoeff,contour,Complex.im_sum,Complex.mul_im]
  have h'(i:Fin n):(cubeCoeff P F x r α a i).im=0:=by
    simp [a,cubeCoeff,contour,Complex.im_sum,Complex.mul_im]
  have e:=real_product wt bn mm _ _ _ _ z d h h' sm
  exact (mul_le_mul_of_nonneg_left e (norm_nonneg (Complex.exp (correction a t)))).trans_eq
    (mul_left_comm _ _ _)
#print axioms chargeAt_bound

#print axioms signed_decay
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
