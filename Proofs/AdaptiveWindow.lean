import AdaptiveCrossing
open MeasureTheory Real Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Specification Experiments CutProjection EndpointVariance ScalarMarked
set_option maxHeartbeats 550000

/-- Fixed-dimension/native-cutoff form of the opposite-half window bound. The
Cramér budget is discharged at the actual moving threshold, not assumed separately. -/
theorem adaptive_window {q M b ρ₀ ρ:ℝ} (hq:2≤q) (M0:0≤M) (bp:0<b)
    (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    ∃ C:ℝ,0<C ∧ ∀ᶠ τ:ℝ in atTop,∀ {p m l:ℕ} (P:RowLaw p) (j:Fin p) (r a t:ℝ),
    0<l → m≤3*l → (m:ℝ)*r^2=1 → 0<r → τ*r*|a|≤1 → τ*r*|t|≤1 →
    momentBound P q M → projectedGap P 1 b ρ₀ →
    let f:=cutPhase {j} τ (fun _=>r) (fun _=> -(r^2)*t/2)
    let θ:=cutPhase {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*t/2)
    let ν:=(P:Measure (Vec p)).withDensity (fun u=>ENNReal.ofReal (likelihood (P:Measure _) θ u))
    ∀u d:ℝ,0≤d → (array ν l).real {z|u≤rowsum f z ∧ rowsum f z≤u+d}≤
       C*(d+exp (-((l:ℝ)*((1-ρ^2)/8)))):=by
  let g:=(1-ρ^2)/8
  have gpos:0<g:=by unfold g;nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  let A:=sqrt (π*(3*b^2/g))
  let C:=exp (1/2)*((sqrt (2*π))⁻¹*A+1)
  have An:0≤A:=sqrt_nonneg _
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have ev:=TiltedHalf.face_budget hq M0 (by norm_num :(0:ℝ)<1) rg
  obtain ⟨D,hD⟩:=Filter.eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop (exp (1*D))] with τ ht
  intro p m l P j r a t lp ml eqr rp ab tb mom gap f θ ν u d dp
  have tp:0<τ:=(exp_pos _).trans_le ht
  have budget:=hD D le_rfl j ht rp ab tb
  let c:=(l:ℝ)*g/(b^2/r^2)
  let ε:=exp (-((l:ℝ)*g))
  have ep:0<ε:=exp_pos _
  have z:=TiltedHalf.interval (m:=l) P j lp mom hq tp bp rn (rn.trans rg.le) r1 gap rp a t u (d+ε) (by linarith) budget
  change (array ν l).real {z| |rowsum f z-u|≤d+ε}≤exp (1/2)*((sqrt (2*π))⁻¹*((d+ε)*sqrt (π/c))+exp (-c*(b^2/r^2))) at z
  have lpos:0<(l:ℝ):=by exact_mod_cast lp
  have cpos:0<c:=by dsimp [c];positivity
  have ce:c*(b^2/r^2)=(l:ℝ)*g:=by unfold c;field_simp
  have ratio:sqrt (π/c)≤A:=by
    apply sqrt_le_sqrt
    rw [div_eq_mul_inv];apply mul_le_mul_of_nonneg_left _ pi_pos.le
    apply (inv_le_comm₀ cpos (by positivity :0<3*b^2/g)).mpr ?_
    rw [inv_div];dsimp [c];field_simp
    have ll: (m:ℝ)≤3*(l:ℝ):=by exact_mod_cast ml
    have mm:=mul_le_mul_of_nonneg_right ll (sq_nonneg r);rw [eqr] at mm
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos bp)]
    nlinarith only [mul_le_mul_of_nonneg_left mm (mul_nonneg gpos.le (sq_nonneg b))]
  have sub:{z:Fin l→Vec p|u≤rowsum f z ∧ rowsum f z≤u+d}⊆{z| |rowsum f z-u|≤d+ε}:=by
    intro z hz;change u≤rowsum f z ∧ rowsum f z≤u+d at hz;change |rowsum f z-u|≤d+ε;exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  letI : IsProbabilityMeasure ν:=(normalized_tilt (P:Measure _) θ (cutPhase_measurable ..) _ (by unfold exponentBound;simp;positivity)
    (cutPhase_bounded {j} tp.le (fun _=>r*a) (fun _=> -(r^2)*a*t/2))).2.2.2.1
  letI : IsProbabilityMeasure (array ν l):=Measure.pi.instIsProbabilityMeasure _
  apply (measureReal_mono (μ:=array ν l) sub).trans (z.trans _)
  rw [neg_mul,ce]
  change exp (1/2)*((sqrt (2*π))⁻¹*((d+ε)*sqrt (π/c))+ε)≤C*(d+ε)
  dsimp only [C]
  rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have m:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ratio (by positivity : 0≤d+ε)) (by positivity :0≤(sqrt (2*π))⁻¹)
  nlinarith only [m,dp]
end SelfNormalized.AdaptiveMarks
end
