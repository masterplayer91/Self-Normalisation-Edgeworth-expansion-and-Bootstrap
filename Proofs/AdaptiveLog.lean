import AdaptiveRow
noncomputable section
open Complex MeasureTheory Metric Real
open scoped BigOperators NNReal
namespace SelfNormalized.ProjectionDisk
theorem bounded_row_coeff_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A B:Ω→ℂ) (ha:Measurable A) (hb:Measurable B)
    (K₁ K₂ : ℝ) (bd : ∀ᵐ x ∂μ, ‖A x‖≤K₁ ∧ ‖B x‖≤K₂)
    (j : Fin 6) : Integrable (fun x=>rowCoeffs (A x) (B x) j) μ := by
  let f := fun a : Prod ℂ ℂ => rowCoeffs a.1 a.2 j
  have hc : Continuous f := by fin_cases j <;> simp [f,rowCoeffs] <;> fun_prop
  have cm := (isCompact_closedBall (0:ℂ) K₁).prod (isCompact_closedBall (0:ℂ) K₂)
  obtain ⟨C,h⟩ := cm.bddAbove_image hc.norm.continuousOn
  apply (integrable_const (μ:=μ) C).mono' (hc.measurable.comp (ha.prodMk hb)).aestronglyMeasurable
  filter_upwards [bd] with x hx
  apply h
  refine ⟨(A x,B x),⟨?_,?_⟩,rfl⟩
  · simpa [mem_closedBall,Complex.dist_eq] using hx.1
  · simpa [mem_closedBall,Complex.dist_eq] using hx.2
end SelfNormalized.ProjectionDisk
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 700000
theorem adaptive_fourth {p} (P:RowLaw p) (J:Finset (Fin p)) (hJ:J.Nonempty) (a b:Plane p)
    {τ q M Y E:ℝ} (ht:1≤τ) (hq:3≤q) (hq4:q≤4) (mom:momentBound P q M) (ey:1≤Y)
    (e0:0≤E) (cut:E*τ≤Y) (sa:sourceMass J a≤E) (sb:2*sourceMass J b≤E^2) :
    let U:=fun x:Vec p=>complexLinear J a τ x+complexSquares J b τ x
    let μ:=(P:Measure (Vec p))
    Integrable (fun x=>‖U x‖^4) μ ∧ (∫x,‖U x‖^4 ∂μ)≤136*(1+J.card*M)*Y^8*τ^(-q) :=by
  intro U μ
  have M0:0≤M:=(integral_nonneg (μ:=μ) (fun x:Vec p=>rpow_nonneg (abs_nonneg (x hJ.choose)) q)).trans (mom _).2
  have K0:0≤1+(J.card:ℝ)*M:=by positivity
  have h1:=projected_fourth_envelope (R:=1) P J hJ a b ht (by linarith) mom (by norm_num)
  simp only [one_mul,one_pow,max_eq_right (show 0≤4-q by linarith),max_eq_right (show 0≤8-q by linarith)] at h1
  have point (x:Vec p):‖U x‖^4≤(‖complexLinear J a τ x‖+‖complexSquares J b τ x‖)^4:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _
  obtain ⟨ma,mb⟩:=complexSource_measurable J a b τ
  have hU:Integrable (fun x=>‖U x‖^4) μ:=h1.1.mono' ((ma.add mb).norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x=>by simpa using point x)
  refine ⟨hU,(integral_mono hU h1.1 point).trans (h1.2.trans ?_)⟩
  have a0:0≤sourceMass J a:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have b0:0≤sourceMass J b:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have sb':sourceMass J b≤E^2:=by linarith
  have e4:sourceMass J a ^4 * τ^(4-q)≤ Y^8*τ^(-q) :=by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 sa 4) (rpow_nonneg (by linarith only [ht]) _)).trans
    simpa only [Nat.cast_ofNat] using (adaptive_weight (q:=q) ht ey e0 cut (by decide:4≤8))
  have e8:sourceMass J b ^4 * τ^(8-q)≤ Y^8*τ^(-q) :=by
    have p:sourceMass J b ^4≤E^8:=by simpa only [←pow_mul] using (pow_le_pow_left₀ b0 sb' 4)
    apply (mul_le_mul_of_nonneg_right p (rpow_nonneg (by linarith only [ht]) _)).trans
    simpa only [Nat.cast_ofNat] using (adaptive_weight (q:=q) ht ey e0 cut (by decide:8≤8))
  calc _ ≤ (136*(Y^8*τ^(-q)))*(1+(J.card:ℝ)*M) := by
           apply mul_le_mul_of_nonneg_right _ K0
           linarith only [e4,e8]
       _ = _ := by ring

theorem adaptive_log_control {p} (P:RowLaw p) (J:Finset (Fin p)) (hJ:J.Nonempty) (a b:Plane p)
    {τ q M Y E H:ℝ} (ht:1≤τ) (hq:3≤q) (hq4:q≤4) (mom:momentBound P q M) (ey:1≤Y)
    (e0:0≤E) (cut:E*τ≤Y) (sa:sourceMass J a≤E) (sb:2*sourceMass J b≤E^2) (hH:0≤H) :
    let U:=fun x:Vec p=>complexLinear J a τ x+complexSquares J b τ x
    let μ:=(P:Measure (Vec p))
    let w:=averagedCoeffs μ (linearForm J a) (squareForm J b)
    let G:=w 0+w 1+w 2
    let u:=(1+J.card*M)*Y^8*τ^(-q)
    let T:=(24+136*Real.exp H/24)*u
    (∀x,(U x).re≤H) → ‖G‖+T≤1/2 →
      (∫x,Complex.exp (U x) ∂μ)≠0 ∧ ‖Complex.log (∫x,Complex.exp (U x) ∂μ)-G‖≤T+(‖G‖+T)^2 :=by
  intro U μ w G u T hr small
  let v:=averagedCoeffs μ (complexLinear J a τ) (complexSquares J b τ)
  obtain ⟨i4,b4⟩:=adaptive_fourth P J hJ a b ht hq hq4 mom ey e0 cut sa sb
  obtain ⟨ma,mb⟩:=complexSource_measurable J a b τ
  obtain ⟨K,K0,bd⟩:=truncated_source_bounds (k:=0) J a b (fun _=>b) τ
  have ints (j:Fin 6):Integrable (fun x=>rowCoeffs (complexLinear J a τ x) (complexSquares J b τ x) j) μ :=
    bounded_row_coeff_integrable μ _ _ ma mb K K (ae_of_all _ fun x=>⟨(bd x).1,(bd x).2.1⟩) j
  have full:cubicMean μ U=∑j,v j:=by
    have id := integrated_coeff_identity μ _ _ ints 1
    rw [show phase (complexLinear J a τ) (complexSquares J b τ) 1=U by funext x;simp [ProjectionDisk.phase,U]] at id
    simpa only [one_pow,one_mul] using id
  have match':‖cubicMean μ U-G‖≤24*u:=by
    rw [full];simpa only [u,←mul_assoc] using adaptive_match P J hJ a b ht hq hq4 mom ey e0 cut sa sb
  let r:=(Real.exp H/24)*(∫x,‖U x‖^4 ∂μ)
  let z:=‖cubicMean μ U‖+r
  have z0:0≤z:=by dsimp [z,r];positivity
  have rbound:r≤(136*Real.exp H/24)*u:=by
    calc r ≤ (Real.exp H/24)*(136*(1+(J.card:ℝ)*M)*Y^8*τ^(-q)) :=mul_le_mul_of_nonneg_left b4 (by positivity)
         _ = _ :=by unfold u;ring
  have zbd:z≤‖G‖+T:=by
    dsimp only [z,T]
    have n:=norm_le_insert' (cubicMean μ U) G
    linarith only [n,match',rbound]
  have logest:=log_row_cubic μ U (ma.add mb) i4 hH (ae_of_all _ hr) (zbd.trans small)
  refine ⟨logest.1,?_⟩
  replace logest:=logest.2
  change ‖Complex.log (∫x,Complex.exp (U x) ∂μ)-cubicMean μ U‖≤r+z^2 at logest
  have rr:=norm_sub_le_norm_sub_add_norm_sub (Complex.log (∫x,Complex.exp (U x) ∂μ)) (cubicMean μ U) G
  have zz:=pow_le_pow_left₀ z0 zbd 2
  have err:r+‖cubicMean μ U-G‖≤T:=by unfold T;linarith only [rbound,match']
  linarith only [rr,logest,err,zz]
theorem adaptive_log_signed {p} (P:RowLaw p) (J:Finset (Fin p)) (hJ:J.Nonempty) (a b:Plane p)
    {τ q M Y E H:ℝ} (ht:1≤τ) (hq:3≤q) (hq4:q≤4) (mom:momentBound P q M) (ey:1≤Y)
    (e0:0≤E) (cut:E*τ≤Y) (sa:sourceMass J a≤E) (sb:2*sourceMass J b≤E^2) (hH:0≤H) :
    let U:=fun x:Vec p=>complexLinear J a τ x+complexSquares J b τ x
    let μ:=(P:Measure (Vec p))
    let w:=averagedCoeffs μ (linearForm J a) (squareForm J b)
    let G:=w 0+w 1+w 2
    let u:=(1+J.card*M)*Y^8*τ^(-q)
    let T:=(24+136*Real.exp H/24)*u
    (∀x,(U x).re≤H) → ‖G‖+T≤1/2 →
      ‖Complex.log (∫x,Complex.exp (U x) ∂μ)-G‖≤T+(‖G‖+T)^2 :=by
  intro U μ w G u T re small
  exact (adaptive_log_control P J hJ a b ht hq hq4 mom ey e0 cut sa sb hH re small).2
end SelfNormalized.CutProjection
