import LiteralLowBands
noncomputable section
open Complex MeasureTheory Real
open scoped BigOperators NNReal
namespace SelfNormalized.ProjectionDisk
theorem log_row_cubic {Ω : Type*} [MeasurableSpace Ω] (μ: Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℂ) (hm : Measurable U)
    (i4 : Integrable (fun x=>‖U x‖^4) μ) {H : ℝ} (hp : 0≤H)
    (hr : ∀ᵐ x ∂μ, (U x).re≤H) :
    let A := ∫ x,U x+(U x)^2/2+(U x)^3/6 ∂μ
    let T := (Real.exp H/24)*(∫ x,‖U x‖^4 ∂μ)
    let M := ‖A‖+T
    M≤1/2 →
      (∫ x,Complex.exp (U x) ∂μ)≠0 ∧ ‖Complex.log (∫x,Complex.exp (U x) ∂μ)-A‖ ≤ T+M^2 := by
  intro A T M small
  let v := (∫ x, Complex.exp (U x) ∂μ)-1
  have ip (j : ℕ) (hj : j≤4) : Integrable (fun x => (U x)^j) μ := by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add i4).mono' (hm.pow_const j).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [norm_pow]
    change ‖U x‖^j ≤ 1+‖U x‖^4
    by_cases hx : ‖U x‖≤1
    · linarith [pow_le_one₀ (norm_nonneg (U x)) hx (n:=j),pow_nonneg (norm_nonneg (U x)) 4]
    · linarith [pow_le_pow_right₀ (le_of_not_ge hx) hj]
  have iu : Integrable U μ := by simpa using ip 1 (by decide)
  have ia : Integrable (fun x=>U x+(U x)^2/2+(U x)^3/6) μ := (iu.add ((ip 2 (by decide)).div_const 2)).add ((ip 3 (by decide)).div_const 6)
  have ie : Integrable (fun x=>Complex.exp (U x)) μ := by
    apply (integrable_const (μ:=μ) (Real.exp H)).mono' hm.cexp.aestronglyMeasurable
    filter_upwards [hr] with x hx
    simpa [Complex.norm_exp] using Real.exp_le_exp.mpr hx
  have hT : ‖v-A‖≤T := by
    have id : v-A = ∫ x, (Complex.exp (U x)-1) - (U x+(U x)^2/2+(U x)^3/6) ∂μ := by
      have ie1 : Integrable (fun x => Complex.exp (U x)-1) μ := ie.sub (integrable_const _)
      rw [integral_sub ie1 ia,integral_sub ie (integrable_const (μ:=μ) (1:ℂ))]
      simp [v,A]
    rw [id]
    apply (norm_integral_le_of_norm_le (i4.const_mul (Real.exp H/24)) ?_).trans_eq
    · rw [integral_const_mul]
    · filter_upwards [hr] with x hx
      rw [show (Complex.exp (U x)-1)-(U x+(U x)^2/2+(U x)^3/6)=
          Complex.exp (U x)-(1+U x+(U x)^2/2+(U x)^3/6) by ring]
      apply (AuditRevision.complex_fourth_remainder _).trans
      nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (max_le hx hp)) (pow_nonneg (norm_nonneg (U x)) 4)]
  have vm : ‖v‖≤M := by dsimp [M];linarith [norm_le_insert' v A]
  have vs : ‖v‖≤1/2 := vm.trans small
  have logerr : ‖Complex.log (1+v)-v‖ ≤ M^2 := by
    apply (Complex.norm_log_one_add_sub_self_le (by linarith : ‖v‖<1)).trans
    have inv : (1-‖v‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
    have mv := pow_le_pow_left₀ (norm_nonneg v) vm 2
    calc
      _ ≤ ‖v‖^2 * (2:ℝ)/2 := by gcongr
      _ = ‖v‖^2 := by ring
      _ ≤ _ := mv
  have la : ‖Complex.log (1+v)-A‖≤T+M^2 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (Complex.log (1+v)) v A]
  constructor
  · intro hz
    have u:‖v‖=1:=by simp [v,hz]
    linarith
  · simpa only [v,add_sub_cancel] using la

end SelfNormalized.ProjectionDisk
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 800000

theorem adaptive_weight {τ q Y E:ℝ} {k:ℕ} (ht:1≤τ) (hy:1≤Y) (he:0≤E) (cut:E*τ≤Y)
    (kl:k≤8) :
    E^k * τ^((k:ℝ)-q)≤Y^8*τ^(-q) :=by
  have hp:0<τ:=by linarith
  rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_natCast,←mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
  exact (pow_le_pow_left₀ (mul_nonneg he hp.le) cut k).trans (pow_le_pow_right₀ hy kl)

/-- On adaptive scale τ, every one of the six cubic modes matches its
signed population counterpart with cost proportional to τ^{-q}; the
imaginary frequency is charged by an integrable polynomial of degree eight. -/
theorem adaptive_match {p} (P:RowLaw p) (J:Finset (Fin p)) (hJ:J.Nonempty) (a b:Plane p)
    {τ q M Y E:ℝ} (ht:1≤τ) (hq:3≤q) (hq4:q≤4) (mom:momentBound P q M) (ey:1≤Y)
    (e0:0≤E) (cut:E*τ≤Y) (sa:sourceMass J a≤E) (sb:2*sourceMass J b≤E^2) :
    let μ:=(P:Measure (Vec p))
    let v:=averagedCoeffs μ (complexLinear J a τ) (complexSquares J b τ)
    let w:=averagedCoeffs μ (linearForm J a) (squareForm J b)
    ‖(∑i,v i)-(w 0+w 1+w 2)‖≤24*(1+J.card*M)*Y^8*τ^(-q) :=by
  intro μ v w
  let K:=1+(J.card:ℝ)*M
  have M0:0≤M:=(integral_nonneg (μ:=μ) (fun x:Vec p=>rpow_nonneg (abs_nonneg (x hJ.choose)) q)).trans (mom _).2
  have K0:0≤K:=by dsimp [K];positivity
  let res:=fun i:Fin 6=>v i-(if i.val<3 then w i else 0)
  have term (i:Fin 6):‖res i‖≤4*K*Y^8*τ^(-q) :=by
    have est:=six_coefficient_moments P J hJ a b ht (by linarith :0≤q) mom e0 sa sb i
    let k:=i.val+1
    have k8:k≤8:=by dsimp [k];omega
    have ew:=adaptive_weight (q:=q) ht ey e0 cut k8
    by_cases lt:i.val<3
    · have k3:k≤3:=by dsimp [k];omega
      have kq:(k:ℝ)≤q:=(show (k:ℝ)≤3 by exact_mod_cast k3).trans hq
      apply (show ‖res i‖≤4*(E^k*K)*τ^((k:ℝ)-q) by simpa only [res,if_pos lt] using est.2 kq).trans
      nlinarith only [mul_le_mul_of_nonneg_left ew K0]
    · have k4:4≤k:=by dsimp [k];omega
      have mq:0≤(k:ℝ)-q:=by linarith only [hq4,(show (4:ℝ)≤k by exact_mod_cast k4)]
      have e:‖res i‖≤2*(E^k*K)*τ^((k:ℝ)-q):=by simpa only [res,if_neg lt,sub_zero,max_eq_right mq] using (show ‖v i‖≤2*(E^k*K)*τ^max 0 ((k:ℝ)-q) from est.1)
      have w0:0≤Y^8*τ^(-q):=mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      nlinarith only [e,mul_le_mul_of_nonneg_left ew K0,mul_nonneg K0 w0]
  have rid:(∑i,res i)=(∑i,v i)-(w 0+w 1+w 2):=by
    unfold res
    rw [Finset.sum_sub_distrib];congr 1
    simp [Fin.sum_univ_succ,add_assoc]
  rw [←rid]
  calc _ ≤ ∑i:Fin 6,‖res i‖:=norm_sum_le ..
       _ ≤ ∑_i:Fin 6,(4*K*Y^8*τ^(-q)):=Finset.sum_le_sum fun i _=>term i
       _ = _:=by simp [K];ring
end SelfNormalized.CutProjection
