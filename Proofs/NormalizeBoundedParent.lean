import RescaleLiftGap
import PrimitiveOrthantCores
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents
/-- Standardization of a truly bounded, centered row law. The displayed
spectral, moment and support constants depend only on the input class. -/
theorem normalize_bounded_parent {p:ℕ}[NeZero p](Q:RowLaw p){κ K M u:ℝ}{q:ℕ}
    (kp:0<κ)(Kp:0<K)(qp:0<q)(up:0≤u)
    (mean:(∫x:Vec p,x ∂(Q:Measure (Vec p)))=0)
    (bounded:∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤u)(mom:momentBound Q q M)(sp:spectralBounds Q κ K):
    let d:=fun i=>(sqrt (correl Q i i))⁻¹;let P:=scaleLaw d Q
    let l:=(sqrt K)⁻¹;let L:=(sqrt κ)⁻¹
    (∀i,l≤d i ∧ d i≤L) ∧ standardRows P ∧
    momentBound P q (L^q*M) ∧ spectralBounds P (κ*l^2) (K*L^2) ∧
    (∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤L*u) ∧
    (∀s b ρ,liftGap Q s b ρ → liftGap P s (b/(min 1 l)^s) ρ):=by
  intro d P l L
  have diag:=EmpiricalReservoir.spectral_diagonal Q sp
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr Kp)
  have Lp:0<L:=inv_pos.mpr (sqrt_pos.mpr kp)
  have vv(i):0<correl Q i i:=kp.trans_le (diag i).1
  have dp(i):0<d i:=inv_pos.mpr (sqrt_pos.mpr (vv i))
  have ranges(i):l≤d i ∧ d i≤L:=⟨inv_anti₀ (sqrt_pos.mpr (vv i)) (sqrt_le_sqrt (diag i).2),
    inv_anti₀ (sqrt_pos.mpr kp) (sqrt_le_sqrt (diag i).1)⟩
  let μ:Measure (Vec p):=Q
  haveI:IsProbabilityMeasure μ:=Q.2
  have iid:Integrable (fun z:Vec p=>z) μ:=by
    apply (integrable_const (μ:=μ) u).mono' measurable_id.aestronglyMeasurable
    filter_upwards [bounded] with z hz;exact hz
  have m0 (i):(∫z:Vec p,z i ∂μ)=0:=by
    have w:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) i).integral_comp_comm iid
    exact w.trans (by change (∫z:Vec p,z ∂μ) i=0;rw [mean];rfl)
  have cf(i j):correl P i j=d i*d j*correl Q i j:=by
    change (∫x:Vec p,x i*x j ∂μ.map (units d))=_
    rw [integral_map (units_measurable d).aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    calc (∫x:Vec p,units d x i*units d x j ∂μ)=∫x:Vec p,(d i*d j)*(x i*x j) ∂μ:=by apply integral_congr_ae;exact ae_of_all _ fun z=>by dsimp [units];ring
         _ = _:=integral_const_mul ..
  refine ⟨ranges,?_,?_,?_,?_,?_⟩
  · intro i;constructor
    · change (∫x:Vec p,x i ∂μ.map (units d))=0
      rw [integral_map (units_measurable d).aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
      change (∫x:Vec p,d i*x i ∂μ)=0;rw [integral_const_mul,m0,mul_zero]
    · rw [cf];dsimp only [d];field_simp [(sqrt_pos.mpr (vv i)).ne'];nlinarith only [sq_sqrt (vv i).le]
  · intro i
    have me:Measurable (fun z:Vec p=>|z i|^q):=(measurable_pi_apply i).abs.pow_const q
    have ii:Integrable (fun z:Vec p=>|z i|^q) μ:=by simpa only [rpow_natCast] using (mom i).1
    have bo:(∫z:Vec p,|z i|^q ∂μ)≤M:=by simpa only [rpow_natCast] using (mom i).2
    have p0:0≤M:=(integral_nonneg (fun z:Vec p=>pow_nonneg (abs_nonneg _) q)).trans bo
    have eq(x:Vec p):|units d x i|^q=(d i)^q*|x i|^q:=by simp only [units,abs_mul,mul_pow,abs_of_pos (dp i)]
    simp only [rpow_natCast]
    change Integrable (fun z:Vec p=>|z i|^q) (μ.map (units d)) ∧ (∫z:Vec p,|z i|^q ∂μ.map (units d))≤_
    rw [integrable_map_measure me.aestronglyMeasurable (units_measurable d).aemeasurable,
        integral_map (units_measurable d).aemeasurable me.aestronglyMeasurable]
    change Integrable (fun x:Vec p=>|units d x i|^q) μ ∧ _
    simp_rw [eq];rw [integral_const_mul]
    exact ⟨ii.const_mul _,mul_le_mul (pow_le_pow_left₀ (dp i).le (ranges i).2 q) bo (integral_nonneg (fun _=>pow_nonneg (abs_nonneg _) q)) (pow_nonneg Lp.le _)⟩
  · intro z;let w:=fun i=>d i*z i
    have h:=sp w
    have two(i):w i^2=d i^2*z i^2:=mul_pow ..
    have lo:l^2*(∑i,z i^2)≤∑i,w i^2:=by rw [Finset.mul_sum];apply sum_le_sum;intro i _;rw [two];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le (ranges i).1 2) (sq_nonneg _)
    have hi:(∑i,w i^2)≤L^2*(∑i,z i^2):=by rw [Finset.mul_sum];apply sum_le_sum;intro i _;rw [two];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dp i).le (ranges i).2 2) (sq_nonneg _)
    have eq:(∑i,∑j,z i*correl P i j*z j)=∑i,∑j,w i*correl Q i j*w j:=by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [cf];dsimp only [w];ring
    rw [eq,mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left lo kp.le).trans h.1,h.2.trans (mul_le_mul_of_nonneg_left hi Kp.le)⟩
  · change ∀ᵐx ∂μ.map (units d),‖x‖≤L*u
    apply (ae_map_iff (units_measurable d).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
    filter_upwards [bounded] with x hx;apply (pi_norm_le_iff_of_nonneg (mul_nonneg Lp.le up)).2
    intro i;change |d i*x i|≤_;rw [abs_mul,abs_of_pos (dp i)]
    exact mul_le_mul (ranges i).2 ((show |x i|≤‖x‖ from norm_le_pi_norm x i).trans hx) (abs_nonneg _) Lp.le
  · intro s b ρ gap;exact liftGap_scale Q d (lt_min zero_lt_one lp) (min_le_left ..)
      (fun i=>(min_le_right ..).trans (ranges i).1) gap
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.normalize_bounded_parent
