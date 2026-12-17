import GaussianCubeLevel
noncomputable section
open MeasureTheory Real Set Matrix Finset Filter
open scoped BigOperators Matrix
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion

private theorem norm_diag {p:ℕ} (d:Vec p) : ‖d‖^2 ≤ ‖fun i k=>d i*d k‖ :=by
  let D:=fun i k=>d i*d k
  have bounds(j:Fin p):‖d j‖≤sqrt ‖D‖:=by
    have v:‖D j j‖≤‖D‖:=(norm_le_pi_norm (D j) j).trans (norm_le_pi_norm D j)
    have x:(d j)^2≤‖D‖:=by dsimp [D] at v;simpa only [←sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (d j))] using v
    rw [Real.norm_eq_abs,←sqrt_sq_eq_abs];exact sqrt_le_sqrt x
  have v:‖d‖≤sqrt ‖D‖:=(pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr bounds
  simpa only [sq_sqrt (norm_nonneg D)] using pow_le_pow_left₀ (norm_nonneg _) v 2

/-- Exact Gaussian-reference same-sample endpoint, computed by a Gram factor
of the rank-one downdated and restandardized covariance. Constants are uniform
over central levels and all factors obeying a common inverse bound J. -/
theorem fitted_gaussian_reference {p:ℕ}[NeZero p] {η J:ℝ}(ep:0<η)(jp:0≤J):
    ∃C:ℝ,0≤C ∧ ∀ (A B:Matrix (Fin p) (Fin p) ℝ),A*B=1 → (∀x:Vec p,‖x‖≤J*‖A*ᵥx‖) →
      (∀j,(A*A.transpose) j j=1) → ∀ (h a:ℝ),0<a → a≤1-η →
      let U:=A.mulVec
      let rad:Vec p→ℝ:=fun z=>
        let d:=fun j=>h*U z j
        factorRadius (fittedFactor A d (B*ᵥd)) a
      |(freq p).real {z|∀j,|U z j|≤rad z}-a| ≤ C*h^2:=by
  let R:=sqrt ((p:ℝ)/η)
  let K:=2+2*p*J^2
  let δ:=1/(4*K)
  let L:=K*R
  let T:=1+R+L*δ
  have K2:2≤K:=by dsimp [K]; linarith only [show (0:ℝ)≤2*p*J^2 by positivity]
  have kp:0<K:=by linarith
  have dp:0<δ:=by dsimp [δ];positivity
  have r0:0≤R:=sqrt_nonneg _
  have lp:0≤L:=mul_nonneg kp.le r0
  refine ⟨(p:ℝ)*(1/δ+4*L*T^2),by positivity,?_⟩
  intro A B inv bound diag h a ap ah U rad
  let v:=factorRadius A a
  obtain ⟨high,vn,vt,level⟩:=gaussian_cube_level A diag ep ap ah
  have mov (z:Vec p):let D:=fun i k=>h^2*U z i*U z k
      ‖D‖≤δ → |rad z-v|≤L*‖D‖:=by
    intro M small
    let d:=fun j=>h*U z j
    let c:=B*ᵥd
    have im:A*ᵥc=d:=by dsimp only [c];rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
    have eq:(fun i k=>d i*d k)=M:=by funext i k;dsimp [d,M];ring
    have mnum:‖d‖^2≤‖M‖:=by rw [←eq];exact norm_diag d
    have bd:‖d‖^2≤δ:=mnum.trans small
    have kd:K*δ=1/4:=by dsimp [δ];field_simp;ring
    have tiny:δ≤1/2:=by dsimp only [δ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [K2]
    have mag:‖c‖≤J*‖d‖:=by simpa only [im] using bound c
    have all:energy c≤1:=by
      have pr:=pow_le_pow_left₀ (norm_nonneg _) mag 2
      have x:0≤(p:ℝ)*J^2:=by positivity
      have y:=mul_le_mul_of_nonneg_left bd x
      have ge:(p:ℝ)*J^2≤K:=by dsimp [K];linarith only [x]
      apply (energy_upper c).trans
      nlinarith only [y,mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg p),mul_le_mul_of_nonneg_right ge dp.le,kd]
    have eb:relativeSize p J ‖d‖<1:=by
      change K*‖d‖^2<1;exact ((mul_le_mul_of_nonneg_left bd kp.le).trans_eq kd).trans_lt (by norm_num)
    have actual:=fitted_factor_quantile A d c ap jp bound im (bd.trans tiny) all eb ⟨R,high⟩
    apply actual.trans
    have t:=mul_le_mul (mul_le_mul_of_nonneg_left mnum kp.le) vt vn (mul_nonneg kp.le (norm_nonneg _))
    dsimp only [relativeSize,L,K] at *
    linarith only [t]
  have me (j):Measurable (fun z=>U z j):=(factor_marginal_preserving A diag j).measurable
  have marg (j):(freq p).map (fun z=>U z j)=PositiveScalar.normalRef:=(factor_marginal_preserving A diag j).map_eq
  have hmain:=gaussian_cube_moving_endpoint (freq p) U me marg rad v h L δ lp dp mov
  have id:{z|∀j,|U z j|≤v}={z|‖A*ᵥz‖≤v}:=by ext z;exact (pi_norm_le_iff_of_nonempty (A*ᵥz)).symm
  have same:(freq p).real {z|∀j,|U z j|≤v}=a:=by rw [id];exact level
  rw [←same]
  apply hmain.trans
  have t0:0≤1+|v|+L*δ:=by positivity
  have tu:1+|v|+L*δ≤T:=by dsimp [T];rw [abs_of_nonneg vn];linarith only [vt]
  have cu:=pow_le_pow_left₀ t0 tu 2
  gcongr
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.fitted_gaussian_reference
