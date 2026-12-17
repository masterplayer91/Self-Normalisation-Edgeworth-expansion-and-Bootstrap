import CubeGaussianCoupling
noncomputable section
open MeasureTheory Real Set Matrix Finset
open scoped BigOperators Matrix
namespace SelfNormalized.EmpiricalCube
open Experiments Specification

private theorem inverse_scale {d x:ℝ}(dp:0≤d)(b:x^2≤d)(dsmall:d≤1/2):
    let v:=sqrt (1-x^2)
    0<v ∧ 1/v≤2 ∧ |1/v-1|≤2*d:=by
  intro v
  have x1:0≤1-x^2:=by linarith
  have s:v^2=1-x^2:=sq_sqrt x1
  have yn:0≤v:=sqrt_nonneg _
  have y1:v≤1:=by nlinarith [sq_nonneg x]
  have ym:1/2≤v:=by
    by_contra! bad
    nlinarith [mul_nonneg yn (show 0≤1/2-v by linarith)]
  have yp:0<v:=by linarith
  have id:(1-v)*(1+v)=x^2:=by nlinarith
  have col:1-v≤d:=by nlinarith [mul_nonneg (sub_nonneg.mpr y1) yn]
  have yv:1≤1/v:=(le_div_iff₀ yp).mpr (by linarith)
  refine ⟨yp,(div_le_iff₀ yp).mpr (by linarith),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr yv)]
  have a:1/v-1=(1-v)/v:=by field_simp
  rw [a,div_le_iff₀ yp];nlinarith only [col,mul_nonneg dp (sub_nonneg.mpr ym)]

def relativeSize (p:ℕ)(J D:ℝ):ℝ:=(2+2*p*J^2)*D^2

theorem coupled_factors {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(d c x:Vec p)
    {J:ℝ} (jp:0≤J) (inv:∀u:Vec p,‖u‖≤J*‖A*ᵥu‖) (image:A*ᵥc=d)
    (ds:‖d‖^2≤1/2) (sm:energy c≤1) :
    |‖(fittedFactor A d c)*ᵥx‖-‖A*ᵥx‖|≤relativeSize p J ‖d‖*‖A*ᵥx‖:=by
  have cn:‖c‖≤J*‖d‖:=by simpa only [image] using inv c
  have sm0:0≤shrink c:=(shrink_id c sm).1
  have sm1:shrink c≤1:=(shrink_id c sm).2.1
  let z:=A*ᵥx
  let w:=∑l,c l*x l
  have wn:|w|≤p*J^2*‖d‖*‖z‖:=by
    have mul:=mul_le_mul cn (inv x) (norm_nonneg _) (by positivity)
    have bd:=mul_le_mul_of_nonneg_left mul (show 0≤(p:ℝ) from Nat.cast_nonneg _)
    change |∑ l,c l*x l|≤_
    apply (gaussian_dot_bound c x).trans
    dsimp [z];nlinarith only [bd]
  have d0:0≤relativeSize p J ‖d‖:=by unfold relativeSize;positivity
  apply (abs_norm_sub_norm_le ..).trans
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg d0 (norm_nonneg _))).mpr
  intro j
  let v:=sqrt (1-(d j)^2)
  have dj:|d j|≤‖d‖:=norm_le_pi_norm d j
  have z0:|z j|≤‖z‖:=norm_le_pi_norm z j
  have qd:(d j)^2≤‖d‖^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) dj 2
  obtain ⟨vp,vinv,vbd⟩:=inverse_scale (sq_nonneg ‖d‖) qd ds
  have frm:((fittedFactor A d c)*ᵥx) j=(z j-shrink c*d j*w)/v:=by
    simp only [Matrix.mulVec,dotProduct,fittedFactor,z,w,v,div_mul_eq_mul_div,←Finset.sum_div,Finset.mul_sum,←Finset.sum_sub_distrib,sub_mul,mul_assoc]
  have e1: |(1/v-1)*z j| ≤ 2*‖d‖^2*‖z‖:=by rw [abs_mul];exact mul_le_mul vbd z0 (abs_nonneg _) (by positivity)
  have e2: |(1/v)*shrink c*d j*w|≤2*(p*J^2)*‖d‖^2*‖z‖:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg sm0,abs_of_pos (by positivity : 0<1/v)]
    have ss:=mul_le_mul vinv sm1 sm0 (by norm_num : (0:ℝ)≤2)
    have ss':=mul_le_mul ss dj (abs_nonneg _) (by norm_num : (0:ℝ)≤2*1)
    exact (mul_le_mul ss' wn (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Pi.sub_apply,Real.norm_eq_abs,frm]
  change |(z j-shrink c*d j*w)/v-z j|≤_
  have eq:(z j-shrink c*d j*w)/v-z j=(1/v-1)*z j-(1/v)*shrink c*d j*w:=by ring
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add e1 e2).trans_eq (by dsimp [relativeSize];ring))

def factorRadius {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(a:ℝ):ℝ :=
  leftRadius (ShiftedInversion.freq p) (fun z=>‖A*ᵥz‖) a

theorem fitted_factor_quantile {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(d c:Vec p)
    {a J:ℝ}(ap:0<a)(jp:0≤J) (inv:∀u:Vec p,‖u‖≤J*‖A*ᵥu‖) (image:A*ᵥc=d)
    (ds:‖d‖^2≤1/2) (sm:energy c≤1) (es:relativeSize p J ‖d‖<1)
    (fin:∃t,a≤(ShiftedInversion.freq p).real {z|‖A*ᵥz‖≤t}) :
  |factorRadius (fittedFactor A d c) a - factorRadius A a| ≤ relativeSize p J ‖d‖*factorRadius A a :=
  radius_coupling _ _ _ ap (by unfold relativeSize;positivity) es (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) fin
    (coupled_factors A d c · jp inv image ds sm)

end SelfNormalized.EmpiricalCube
