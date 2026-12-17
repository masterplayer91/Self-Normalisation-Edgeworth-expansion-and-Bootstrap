import Theorem43SingleObserved

/-!
# Ordinary single wild bootstrap for absolute maxima

The main results are in `SelfNormalized.ShortBand`. For the probability
model and quantile convention see `WildCube.Parameters`, `WildCube.Data`
and `WildCube.fitted` in Theorem43SingleProgress.

* `fixed_linear` only requires the linear Cramér gap in fixed dimension.
* `fixed_data` and `growing_single` use the original projected gap.
* `envelope` is valid for all dimensions.
* `rank_square` and `core_expansion` hold with dimension-independent
  constants. The latter is a signed expansion for coverage error.
* `near_expansion` bounds the contribution outside the central range.
* `tail_iff` identifies the estimate needed for the relaxed upper bound.
  The cutoff dimension is existential. The leading signed term has not
  been bounded uniformly over the rest of the dimension range.

No double calibration is used. The auxiliary Gaussian smoothing and the
bounded-parent comparison are proof devices only.
-/

/-! ## Frequency window and Gaussian smoothing -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
def radiusK (k:ℕ) (x:ℝ) := sqrt (4*((k:ℝ)+1)*log x)
def feeK (k:ℕ) (e:ℝ) := e⁻¹*(4*((k:ℝ)+1))
def sigma (k:ℕ) (e x:ℝ) := radiusK k x/(e*x)
def price (x:ℝ) := (1+log x)/x

theorem gaussian_payment (k:ℕ) {a d:ℝ} (ap:0<a) (z:ℝ) (zp:0≤z) (hl:a*z≤d) :
    (freq k).real {y | ∃j,d < |a*y j|} ≤ 2*k*exp (-z^2/4) := by
  let J : Fin k → Set (V k) := fun j=>{y | d < |a*y j|}
  have eq : {y:V k | ∃j,d < |a*y j|}=⋃j,J j := by ext x;simp [J]
  rw [eq]
  apply (measureReal_iUnion_fintype_le (μ:=freq k) J).trans
  have u (j:Fin k):(freq k).real (J j)≤2*exp (-z^2/4):=by
    have mp : MeasurePreserving (fun y:V k=>y j) (freq k) PositiveScalar.normalRef :=
      PositiveScalar.eval_preserve PositiveScalar.normalRef j
    have h:PositiveScalar.normalRef.real {x:ℝ | z < abs x} ≤ 2*exp (-z^2/4):=
      GrowingGaussian.normal_tail zp
    rw [←mp.map_eq,map_measureReal_apply mp.measurable
      (show MeasurableSet {x:ℝ|z<abs x} from measurableSet_lt measurable_const measurable_id.abs)] at h
    apply le_trans _ h
    apply measureReal_mono _ (measure_ne_top _ _)
    intro y hy
    change d < |a*y j| at hy
    rw [abs_mul,abs_of_pos ap] at hy
    exact lt_of_mul_lt_mul_left (hl.trans_lt hy) ap.le
  apply (Finset.sum_le_sum (fun j _=>u j)).trans_eq
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem gaussian_small (k:ℕ) :
    ∀ᶠ x:ℝ in atTop, 1≤radiusK k x ∧ (x^k*exp (-(radiusK k x)^2/4) ≤ x⁻¹) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with x hx xp
  have q:1≤4*((k:ℝ)+1)*log x:=by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (zero_le_one.trans hx)]
  refine ⟨le_sqrt_of_sq_le (by simpa using q),?_⟩
  unfold radiusK
  rw [sq_sqrt (zero_le_one.trans q),←exp_log xp,←exp_nat_mul,log_exp,←exp_add,←exp_neg,exp_le_exp]
  linarith

theorem sigma_bounds {k:ℕ} {e x:ℝ} (ep:0<e) (eu:e≤1) (xp:0<x) (large:1≤radiusK k x) :
    0<sigma k e x ∧ x⁻¹≤sigma k e x ∧ sigma k e x*radiusK k x≤feeK k e*price x := by
  have lp:=zero_lt_one.trans_le large
  unfold sigma price feeK
  refine ⟨by positivity,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),inv_mul_eq_div,mul_div_cancel_right₀ _ xp.ne']
    exact eu.trans large
  · have q:0≤4*((k:ℝ)+1)*log x:=by
      by_contra! h
      rw [radiusK,sqrt_eq_zero_of_nonpos h.le] at large
      linarith
    rw [show radiusK k x/(e*x)*radiusK k x=e⁻¹*((radiusK k x)^2/x) by ring,radiusK,sq_sqrt q]
    apply le_trans (b:=e⁻¹*((4*((k:ℝ)+1)*(1+log x))/x))
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith) (by positivity)) xp.le) (by positivity)
    exact le_of_eq (by ring)
theorem fee_nonneg (k:ℕ){e:ℝ}(ep:0<e):0≤feeK k e:=by unfold feeK;positivity
theorem price_small : Tendsto price atTop (𝓝 0) := by
  have l:Tendsto (fun x:ℝ=>1+log x) atTop atTop:=tendsto_atTop_mono (fun x:ℝ=>le_add_of_nonneg_left zero_le_one) tendsto_log_atTop
  have v:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp l
  rw [←show exp 1*0=(0:ℝ) from mul_zero _]
  apply (v.const_mul _).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  simp only [Function.comp_apply,rpow_one,neg_mul,one_mul,price]
  rw [mul_left_comm,←exp_add,show 1+-(1+log x) = -log x by ring,exp_neg,exp_log xp,div_eq_mul_inv]

end SelfNormalized.ShortBand
end
end

/-! ## Transfer of the Gaussian boundary error -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open WildFourier
theorem unit_noise_transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X→ℝ) (hg : MemLp g 2 μ) (A S : Set X) (D : Set Y) (B : Set (X×Y))
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hB : MeasurableSet B)
    (agreement : ∀ x ∉ S, ∀ y ∉ D, (x∈A ↔ (x,y)∈B)) :
    |(∫ x in A,g x ∂μ) - ∫ x,g x*ν.real ((fun y => (x,y)) ⁻¹' B) ∂μ| ≤
      (∫ x in S, |g x| ∂μ)+ν.real D*(∫ x, |g x| ∂μ) := by
  classical
  let b := fun x => ν.real ((fun y => (x,y)) ⁻¹' B)
  have hb (x:X) : 0≤b x ∧ b x≤1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have htail : 0≤ν.real D := ENNReal.toReal_nonneg
  have ig := hg.integrable (by norm_num : (1:ENNReal)≤2)
  have hbmeas : Measurable b := (measurable_measure_prodMk_left (ν:=ν) hB).ennreal_toReal
  have ib : Integrable (fun x => g x*b x) μ := by
    apply ig.norm.mono' (hg.aestronglyMeasurable.mul hbmeas.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖g x*b x‖ ≤ ‖g x‖
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb x).1,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2
  have localBound (x:X) : |A.indicator g x-g x*b x| ≤ S.indicator (fun z => |g z|) x + (ν.real D)*|g x| := by
    have en (a : ℝ) : |g x*a| = |g x| * |a| := abs_mul ..
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx,show g x-g x*b x=g x*(1-b x) by ring,en,
        abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
      by_cases hs : x∈S
      · rw [Set.indicator_of_mem hs]
        nlinarith [mul_nonneg (abs_nonneg (g x)) (hb x).1,mul_nonneg htail (abs_nonneg (g x))]
      · rw [Set.indicator_of_not_mem hs,zero_add]
        have incl : univ ⊆ ((fun y => (x,y)) ⁻¹' B) ∪ D := by
          intro y _; by_cases hd:y∈D
          · exact Or.inr hd
          · exact Or.inl ((agreement x hs y hd).mp hx)
        have m := (measureReal_mono (μ:=ν) incl).trans (measureReal_union_le ..)
        rw [measureReal_univ_eq_one] at m
        change 1 ≤ b x+ν.real D at m
        rw [mul_comm (ν.real D)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [Set.indicator_of_not_mem hx,zero_sub,abs_neg,en,abs_of_nonneg (hb x).1]
      by_cases hs:x∈S
      · rw [Set.indicator_of_mem hs]
        nlinarith [mul_nonneg (abs_nonneg (g x)) (sub_nonneg.mpr (hb x).2),mul_nonneg htail (abs_nonneg (g x))]
      · rw [Set.indicator_of_not_mem hs,zero_add,mul_comm (ν.real D)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine measureReal_mono ?_ (measure_ne_top ν D)
        intro y hy
        by_contra hd
        exact hx ((agreement x hs y hd).mpr hy)
  have major : Integrable (fun x => S.indicator (fun z => |g z|) x + ν.real D * |g x|) μ :=
    (ig.abs.indicator hS).add (ig.abs.const_mul _)
  change |(∫ x in A,g x ∂μ) - ∫ x,g x*b x ∂μ| ≤ _
  rw [←integral_indicator hA,←integral_sub (ig.indicator hA) ib,←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le major (ae_of_all _ localBound)).trans
  rw [integral_add (ig.abs.indicator hS) (ig.abs.const_mul _),integral_indicator hS,integral_const_mul]
private theorem gaussian_strip (t d : ℝ) (hd : 0 ≤ d) :
    (gaussianReal 0 1).real {x | |x-t|≤d} ≤ 2*(Real.sqrt (2*Real.pi))⁻¹*d := by
  have eqs : {x : ℝ | |x-t|≤d}=Icc (t-d) (t+d) := by
    ext x; change |x-t|≤d ↔ _; rw [abs_le];constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [eqs,measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  have b (x:ℝ) : gaussianPDFReal 0 1 x ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  apply (integral_mono (integrable_gaussianPDFReal 0 1).restrict
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) b).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : t-d ≤ t+d),smul_eq_mul]
  ring

private theorem faceMeas {X : Type*} [MeasurableSpace X] (q : X→ℝ) (hq : Measurable q)
    (strict : Bool) (t:ℝ) : MeasurableSet {x | face strict t (q x)} := by
  cases strict
  · exact measurableSet_le measurable_const hq
  · exact measurableSet_lt measurable_const hq

/-- The signed side of (F1) for an arbitrary dependent Gaussian reference
(or any coupling with standard Gaussian marginals). The noise law may be
arbitrary; each endpoint may be open or closed. -/
theorem unit_gaussian_faces {J Y : Type*} [Fintype J] [MeasurableSpace Y]
    (G : Measure (J→ℝ)) (N : Measure Y) [IsProbabilityMeasure G] [IsProbabilityMeasure N]
    (gm : ∀ j,G.map (fun x => x j)=gaussianReal 0 1)
    (g : (J→ℝ)→ℝ) (hg : MemLp g 2 G) (unit:g=fun _=>1) (z : J→Y→ℝ) (hz : ∀ j,Measurable (z j))
    (t : J→ℝ) (strict : J→Bool) (d : ℝ) (hd : 0≤d) :
    |(∫ x in {x | ∀ j,face (strict j) (t j) (x j)},g x ∂G) -
      ∫ x,g x*N.real {y | ∀ j,face (strict j) (t j) (x j+z j y)} ∂G| ≤
    (Fintype.card J:ℝ)*(2*(Real.sqrt (2*Real.pi))⁻¹*d)+
      N.real {y | ∃ j,d < |z j y|} := by
  classical
  let A := {x : J→ℝ | ∀ j,face (strict j) (t j) (x j)}
  let B := {v : (J→ℝ)×Y | ∀ j,face (strict j) (t j) (v.1 j+z j v.2)}
  let D := {y : Y | ∃ j,d < |z j y|}
  let S := ⋃ j,{x : J→ℝ | |x j-t j|≤d}
  have ha : MeasurableSet A := by
    simp only [A,setOf_forall];apply MeasurableSet.iInter;intro j
    exact faceMeas (fun x : J→ℝ => x j) (measurable_pi_apply j) (strict j) (t j)
  have hb : MeasurableSet B := by
    simp only [B,setOf_forall];apply MeasurableSet.iInter;intro j
    exact faceMeas (fun v : (J→ℝ)×Y => v.1 j+z j v.2)
      (((measurable_pi_apply j).comp measurable_fst).add ((hz j).comp measurable_snd)) (strict j) (t j)
  have hs : MeasurableSet S := MeasurableSet.iUnion (fun j=>measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply j).sub_const _)) measurable_const)
  have agree (x:J→ℝ) (hxs:x∉S) (y:Y) (hy:y∉D) : x∈A ↔ (x,y)∈B := by
    apply forall_congr';intro j
    have h1 : d < |x j-t j| := lt_of_not_ge (fun hc=>hxs (mem_iUnion.mpr ⟨j,hc⟩))
    have h2 : |z j y|≤d := le_of_not_gt (fun hc=>hy ⟨j,hc⟩)
    rcases lt_abs.mp h1 with h|h
    · have hp : t j<x j := by linarith
      have hr : t j<x j+z j y := by linarith [(abs_le.mp h2).1]
      cases strict j <;> simp [face,hp,hp.le,hr,hr.le]
    · have hp : x j<t j := by linarith
      have hr : x j+z j y<t j := by linarith [(abs_le.mp h2).2]
      cases strict j <;> simp [face,not_le.mpr hp,not_le.mpr hr,not_lt.mpr hp.le,not_lt.mpr hr.le]
  have base := unit_noise_transfer G N g hg A S D B ha hs hb agree
  apply base.trans
  rw [unit];simp only [abs_one,setIntegral_const,smul_eq_mul,integral_const,measureReal_univ_eq_one,one_smul,mul_one]
  apply add_le_add_right
  simp only [Measure.real_def, Measure.restrict_apply_univ]
  apply (measureReal_iUnion_fintype_le (μ:=G) _).trans
  rw [←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  apply Finset.sum_le_sum;intro j _
  have m := gaussian_strip (t j) d hd
  have sm : MeasurableSet {v:ℝ | |v-t j|≤d} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub_const _)) measurable_const
  rw [←gm j,map_measureReal_apply (measurable_pi_apply j) sm] at m
  exact m
end SelfNormalized.ShortBand
end
end

/-! ## Variable Fourier volume -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open ShiftedInversion FixedDimension
open Specification Experiments CutProjection ProjectionDisk
set_option maxHeartbeats 1100000
theorem variable_volume (k:ℕ) {κ c:ℝ}(kp:0<κ)(cp:0<c):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β H A B U:ℝ}, n⁻¹≤β→1≤H→0≤A→0≤B→0≤U→
    ∀(F R:V k→ℂ),
     (∀ξ, 1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)→‖F ξ-R ξ‖≤U*β*H^8*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     (∀ξ, ‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
     (∀ξ, ‖R ξ‖≤B*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     ∀σ:ℝ,n⁻¹≤σ→
     (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*(U+A+B)*β*H^8 :=by
  let d:=min c (κ/2)/4
  have dp:0<d:=by dsimp [d];positivity
  let G:=polyCost 8 κ
  have gp:0≤G:=by dsimp [G,polyCost];positivity
  let Vc:=(sqrt (2*π))⁻¹^2*sqrt (π/(κ/2))
  have vp:0≤Vc:=by dsimp [Vc];positivity
  let Y:=(sqrt (2*π))⁻¹^k
  have yp:0≤Y:=by dsimp [Y];positivity
  let C:=1+G*Vc^k+Y*(1+G)
  have cp':0<C:=by dsimp [C];positivity
  refine ⟨C,cp',?_⟩
  filter_upwards [band_penalty (E:=10*k) dp (by norm_num : (0:ℝ)<1/32),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).eventually_ge_atTop 2] with n decay n1 rad
  intro β H A B U bdu H1 an bn un F R low far ref σ s0
  have np:0<n:=by linarith
  have sp:0<σ:=(inv_pos.mpr np).trans_le s0
  have βp:0≤β:=(inv_nonneg.mpr np.le).trans bdu
  let E:=fun z:V k=>energy σ z
  have en(z:V k):0≤E z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have esc (z:V k): (∑j,((σ⁻¹ • z) j)^2)=E z:=by simp [E,energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have sqrtB {x:ℝ} (xn:0≤x):1+sqrt x≤2+x:=by nlinarith [sq_nonneg (sqrt x-1),sq_sqrt xn]
  have pbd (z:V k):(1+sqrt (E z))^8*exp (-κ*E z)≤G*exp (-(κ/2)*E z):=by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (sqrtB (en z)) _) (exp_pos _).le).trans (poly_gaussian kp (en z) 8)
  let N:=n^(1/32:ℝ)
  have Nn: N≤n:=by dsimp [N];simpa only [rpow_one] using rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/32:ℝ)≤1)
  have N0:0≤N:=by dsimp [N];positivity
  have strong(z:V k)(out:¬1+sqrt (E z)≤n^(1/64:ℝ)):N/4≤E z:=by
    have x:n^(1/64:ℝ)/2≤sqrt (E z):=by linarith
    have sq:=pow_le_pow_left₀ (by positivity) x 2
    rw [div_pow,←rpow_mul_natCast np.le,show (1/64:ℝ)*(2:ℕ)=1/32 by norm_num,sq_sqrt (en z)] at sq
    exact_mod_cast sq
  let floor:=(A+B*G)*exp (-d*N)
  have floor0:0≤floor:=by dsimp [floor];positivity
  let coeff:=U*β*H^8*G
  have coeffp:0≤coeff:=by dsimp [coeff];positivity
  have point(z:V k): ‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖≤coeff*exp (-(κ/2)*E z)+floor:=by
    by_cases central:1+sqrt (E z)≤n^(1/64:ℝ)
    · obtain ll:=low (σ⁻¹ • z) (esc z ▸ central)
      rw [esc z,mul_assoc (U*β*H^8)] at ll
      apply ll.trans;apply le_add_of_le_of_nonneg _ floor0
      simpa only [coeff,mul_assoc] using mul_le_mul_of_nonneg_left (pbd z) (show 0≤U*β*H^8 by positivity)
    · have out:=strong z central
      have mn:N/4≤min (E z) n:=le_min out (by linarith)
      have hc:d*N≤c*(min (E z) n):=by
        have mul:=mul_le_mul_of_nonneg_left mn cp.le
        dsimp [d];nlinarith only [mul,mul_le_mul_of_nonneg_right (min_le_left c (κ/2)) N0]
      have hk:d*N≤(κ/2)*E z:=by
        have mul:=mul_le_mul_of_nonneg_left out (by linarith : 0≤κ/2)
        dsimp [d];nlinarith only [mul,mul_le_mul_of_nonneg_right (min_le_right c (κ/2)) N0]
      have fa:=far (σ⁻¹ • z);have re:=ref (σ⁻¹ • z)
      rw [esc z] at fa re;rw [mul_assoc] at re
      have fa':=fa.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -c*min (E z) n≤ -d*N by linarith)) an)
      have re' := re.trans (mul_le_mul_of_nonneg_left ((pbd z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(κ/2)*E z≤ -d*N by linarith)) gp)) bn)
      apply (norm_sub_le ..).trans (le_add_of_nonneg_of_le (mul_nonneg coeffp (exp_pos _).le) _)
      dsimp [floor];linarith only [fa',re',show (A+B*G)*exp (-d*N)=A*exp (-d*N)+B*(G*exp (-d*N)) by ring]
  have im : Integrable (fun z:V k=>exp (-(κ/2)*E z)) (freq k):=by
    apply (integrable_const (μ:=freq k) (1:ℝ)).mono' _ (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg kp.le (en z)]))
    apply Measurable.aestronglyMeasurable;unfold E energy;fun_prop
  have ib:=integral_mono_of_nonneg (μ:=freq k) (ae_of_all _ fun _=>norm_nonneg _) ((im.const_mul coeff).add (integrable_const floor)) (ae_of_all _ point)
  simp only [Pi.add_apply] at ib
  rw [integral_add (im.const_mul coeff) (integrable_const floor),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at ib
  let X:=(sqrt (2*π)*σ)⁻¹^k
  have Xp:0≤X:=by dsimp [X];positivity
  have factor:X*(((sqrt (2*π))⁻¹*(σ*sqrt (π/(κ/2))))^k)=Vc^k:=by
    dsimp [X,Vc];rw [←mul_pow];congr 1;field_simp;ring
  have xeq:X≤Y*n^(10*(k:ℝ)):=by
    have d:n^(-10:ℝ)≤σ:=(rpow_le_rpow_of_exponent_le n1 (show (-10:ℝ)≤ -1 by norm_num)).trans (by rwa [rpow_neg_one])
    calc X≤(sqrt (2*π)*n^(-10:ℝ))⁻¹^k:=by dsimp [X];gcongr
         _=Y*n^(10*(k:ℝ)):=by dsimp [Y];rw [mul_inv, mul_pow,←rpow_neg np.le,neg_neg,←rpow_mul_natCast np.le]
  have vbd:=gaussian_frequency_volume (show 0<κ/2 by linarith) sp k
  have mb:=mul_le_mul_of_nonneg_left (ib.trans (add_le_add_right (mul_le_mul_of_nonneg_left vbd coeffp) _)) Xp
  have fl:X*floor≤Y*(A+B*G)*β:=by
    apply (mul_le_mul_of_nonneg_right xeq (show 0≤floor by dsimp [floor];positivity)).trans
    dsimp [floor,N] at *
    calc _=(Y*(A+B*G))*(n^(10*(k:ℝ))*exp (-d*n^(1/32:ℝ))):=by ring
         _≤_:=mul_le_mul_of_nonneg_left (decay.trans bdu) (by positivity)
  have h8:1≤H^8:=one_le_pow₀ H1
  have main: X*(coeff*((sqrt (2*π))⁻¹*(σ*sqrt (π/(κ/2))))^k)=coeff*Vc^k:=by rw [←factor];ring
  change X*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k)≤_
  apply mb.trans
  rw [mul_add,main]
  have inc:=mul_le_mul_of_nonneg_left h8 (show 0≤Y*(A+B*G)*β by positivity)
  let T:=(U+A+B)*β*H^8
  have Tn:0≤T:=by dsimp [T];positivity
  have ub: U*β*H^8≤T:=by dsimp [T];gcongr <;> linarith
  have za:A+B*G≤(1+G)*(U+A+B):=by nlinarith only [un,bn,mul_nonneg gp (add_nonneg un an)]
  have term1:coeff*Vc^k≤G*Vc^k*T:=by
    calc _=(G*Vc^k)*(U*β*H^8):=by dsimp [coeff];ring
         _≤_:=mul_le_mul_of_nonneg_left ub (by positivity)
  have term2:X*floor≤Y*(1+G)*T:=by
    apply fl.trans;apply (le_mul_of_one_le_right (show 0≤Y*(A+B*G)*β by positivity) h8).trans
    calc _ ≤Y*((1+G)*(U+A+B))*β*H^8:=by gcongr
         _ = _ :=by dsimp [T];ring
  apply (add_le_add term1 term2).trans
  rw [show C*(U+A+B)*β*H^8=C*T by dsimp [T];ring]
  rw [←add_mul];apply mul_le_mul_of_nonneg_right _ Tn;dsimp [C];linarith
end SelfNormalized.ShortBand
end
end

/-! ## Removal of the smoothing -/

section
noncomputable section
namespace SelfNormalized.ShortBand
open FixedDimension
open ShiftedInversion ProjectedSandwich MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators

theorem smooth_unit {k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (P G : Measure (ShiftedInversion.V k)) (N : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    [IsProbabilityMeasure N] (gm : ∀j,G.map (fun x=>x j)=gaussianReal 0 1)
    (g : ShiftedInversion.V k→ℝ) (hg : MemLp g 2 G) (unit:g=fun _=>1) (z : Fin k→Y→ℝ) (hz : ∀j, Measurable (z j))
    (strict : Fin k→Bool) (t : ShiftedInversion.V k) {d : ℝ} (hd : 0≤d) (E : ℝ)
    (smooth : ∀ b ∈ ({-d,d} : Set ℝ),
      |(∫x,noisy N z strict t b x ∂P) - ∫x,g x*noisy N z strict t b x ∂G| ≤ E) :
    let τ := N.real {y | ∃ j, d< |z j y|}
    |P.real (event strict t) - ∫x in event strict t,g x ∂G| ≤ E+τ+
      ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))+τ) := by
  intro τ
  obtain ⟨L,U⟩ := probability_sandwich P N z hz strict t d
  have lift (b:ℝ) (hb:|b|≤d) :
      |(∫ x in event strict t, g x ∂G) - ∫ x,g x*noisy N z strict t b x ∂G| ≤
        ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))+τ) := by
    have H := unit_gaussian_faces G N gm g hg unit (fun j y=>z j y+b)
       (fun j=>(hz j).add_const b) t strict (2*d) (by linarith)
    simp only [Fintype.card_fin] at H
    apply H.trans
    apply add_le_add_left
    refine measureReal_mono (μ:=N) ?_ (measure_ne_top N _)
    rintro y ⟨j,hj⟩; refine ⟨j,?_⟩
    have v := abs_add_le (z j y) b
    change 2*d< |z j y+b| at hj
    linarith
  have l := abs_le.mp (lift (-d) (by simp [abs_of_nonneg hd]))
  have u := abs_le.mp (lift d (by simp [abs_of_nonneg hd]))
  have l' := abs_le.mp (smooth (-d) (by simp))
  have u' := abs_le.mp (smooth d (by simp))
  apply abs_le.mpr
  constructor <;> dsimp only [τ] at * <;> linarith

private theorem fixed_noise_shift {k:ℕ} (s:Fin k→Bool)(t:ShiftedInversion.V k)(σ b:ℝ)(x:ShiftedInversion.V k):
    noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b x =
      (freq k).real {z | x+σ • z ∈ event s (fun j=>t j-b)} :=by
  unfold noisy
  apply congrArg (fun S=>(freq k).real S)
  ext u
  change (∀i,WildFourier.face _ _ _) ↔ (∀i,WildFourier.face _ _ _)
  apply forall_congr';intro j
  change WildFourier.face (s j) (t j) (x j+(σ*u j+b)) ↔ WildFourier.face (s j) (t j-b) (x j+σ*u j)
  cases s j <;> simp only [WildFourier.face,Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro h <;> linarith

/-- Recover an unsmoothed orthant probability from a single fixed real tilt. The
reference density is frozen at the original threshold even on displaced tests. -/
theorem short_desmooth {k:ℕ} (P G : Measure (ShiftedInversion.V k)) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (gm : ∀j,G.map (fun x=>x j)=gaussianReal 0 1) (g : ShiftedInversion.V k→ℝ) (hm : Measurable g) (hg : MemLp g 2 G) (unit:g=fun _=>1)
    (t : ShiftedInversion.V k) (s : Fin k→Bool) (m:ℕ) {d σ H b:ℝ}
    (dp:0<d)(sp:0<σ)(h0:0≤H)(hh:H≤1+∑j,t j)(hp:0≤∑j,t j)(bp:0≤b)(kd:(k:ℝ)*d≤1/2)
    (im:Integrable (fun x=>exp (ShiftedInversion.dot 1 x)) P)
    (ig:Integrable (fun x=>g x*exp (ShiftedInversion.dot 1 x)) G)
    (fourier:(sqrt (2*π)*σ)⁻¹^k*(∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G g id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ b*H^m) :
    let τ:=(freq k).real {y | ∃j,d < |σ*y j|}
    |P.real (event s t) - ∫x in event s t,g x ∂G| ≤
      exp (σ^2*k/2)*(2^m*b)*((m.factorial:ℝ)*exp 1)+τ+
      ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))+τ) :=by
  intro τ
  let B:=exp (σ^2*k/2)*(2^m*b)*((m.factorial:ℝ)*exp 1)
  let z:=fun j (x:ShiftedInversion.V k)=>σ*x j
  have rz(j):Measurable (z j):=measurable_const.mul (measurable_pi_apply j)
  have dr:=smooth_unit P G (freq k) gm g hg unit z rz s t dp.le B
  apply dr
  intro b' hb
  have up:b'≤d:=by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with e|e <;> rw [e] <;> linarith
  have charge:H/2≤1+∑j,(t j-b'):=by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [kd,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg k),hh,hp]
  have scale:(2:ℝ)^m*b*(H/2)^m=b*H^m:=by rw [div_pow];field_simp;ring
  have ref:=fixed_tilt_inversion P G (fun _=>1) g id id measurable_const hm (integrable_const 1)
    (hg.integrable (by norm_num)) measurable_id measurable_id (fun j=>t j-b') s m sp (by positivity : 0≤H/2)
    charge (show 0≤2^m*b by positivity) (by simpa using im) ig (by rwa [scale])
  let S:=event s (fun j=>t j-b')
  have mS:MeasurableSet S:=by
    simp only [S,event,setOf_forall];apply MeasurableSet.iInter;intro i
    cases s i
    · exact measurableSet_le measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  have p1:=smoothed_event_bandwidth sp P (fun _=>1) id measurable_const (integrable_const 1) measurable_id S mS
  have p2:=smoothed_event_bandwidth sp G g id hm (hg.integrable (by norm_num)) measurable_id S mS
  change |(∫x,noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂P)-(∫x,g x*noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂G)|≤B
  simp_rw [fixed_noise_shift]
  simp only [id_eq,one_mul,S] at p1 p2
  rw [p1,p2]
  exact ref
end SelfNormalized.ShortBand
end
end

/-! ## Frequency tails on a short band -/

section
open MeasureTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube FixedDimension
open ShiftedInversion

def clipped {k:ℕ} (T:ℝ) (F:V k→ℂ) (v:V k):ℂ:=if ∀j,|v j|≤T then F v else 0

/-- Frequency truncation inside the existing fixed-tilt inversion theorem.
The characteristic function may return arbitrarily close to one outside the
finite Cramér band. The Gaussian bandwidth pays for that part separately. -/
theorem tail_payment {k:ℕ} (F R:V k→ℂ)(mf:Measurable F)(mr:Measurable R)
    {σ T A C:ℝ} (sp:0<σ)(tp:0<T)(fb:∀x,‖F x‖≤A)(rb:∀x,‖R x‖≤C) :
    ∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k ≤
      (∫z,‖clipped T F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k)+
        A*((freq k).real {y | ∃j,T < |σ⁻¹*y j|}):=by
  let u:=fun z:V k=>σ⁻¹ • z
  have mu:Measurable u:=by dsimp [u];fun_prop
  let E: Set (V k):={z|∃j,T < |σ⁻¹*z j| }
  have me:MeasurableSet E:=by
    have eq:E=⋃j:Fin k,{z : V k | T< |σ⁻¹*z j| }:=by ext x;simp [E]
    rw [eq];exact MeasurableSet.iUnion fun j=>measurableSet_lt measurable_const (measurable_const.mul (measurable_pi_apply j)).abs
  have md:MeasurableSet {z : V k | ∀j,|z j|≤T}:=by
    have eq:{z : V k | ∀j,|z j|≤T}=⋂j:Fin k,{z : V k | |z j|≤T}:=by ext x;simp
    rw [eq];exact MeasurableSet.iInter fun _=>measurableSet_le (measurable_pi_apply _).abs measurable_const
  have mfc:Measurable (clipped T F):=Measurable.ite md mf measurable_const
  have ap:0≤A:=(norm_nonneg (F 0)).trans (fb 0)
  have sc (z):‖clipped T F z‖≤A:=by dsimp [clipped];split <;> simp_all
  have i:Integrable (fun z=>‖clipped T F (u z)-R (u z)‖) (freq k):=by
    apply (integrable_const (μ:=freq k) (A+C)).mono' (((mfc.comp mu).sub (mr.comp mu)).norm.aestronglyMeasurable)
    exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_norm];exact (norm_sub_le ..).trans (add_le_add (sc _) (rb _))
  have j:Integrable (E.indicator (fun _=>A)) (freq k):=(integrable_const _).indicator me
  have pt(z:V k):‖F (u z)-R (u z)‖≤‖clipped T F (u z)-R (u z)‖+E.indicator (fun _=>A) z:=by
    by_cases hz:z∈E
    · obtain ⟨j,hj⟩:=hz
      have out:¬∀j,|(u z) j|≤T:=fun a=>(not_le.mpr hj) (a j)
      rw [clipped,if_neg out,indicator_of_mem (show z∈E from ⟨j,hj⟩),zero_sub,norm_neg]
      exact (norm_sub_le ..).trans ((add_le_add_right (fb _) _).trans_eq (add_comm _ _))
    · have yes:∀j,|(u z) j|≤T:=fun j=>le_of_not_gt (fun hj=>hz ⟨j,hj⟩)
      rw [clipped,if_pos yes,indicator_of_not_mem hz,add_zero]
  have m:=integral_mono_of_nonneg (μ:=freq k) (ae_of_all _ fun z=>norm_nonneg (F (u z)-R (u z)))
    (i.add j) (ae_of_all _ pt)
  simp only [Pi.add_apply] at m
  rw [integral_add i j,integral_indicator me,setIntegral_const] at m
  change _≤(∫z,‖clipped T F (u z)-R (u z)‖ ∂freq k)+_
  apply m.trans
  rw [smul_eq_mul,mul_comm ((freq k).real E)]


theorem radius_eventually {e:ℝ} (ep:0<e):
    ∀ᶠ n:ℝ in atTop, n^(1/64:ℝ) ≤ e*n := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<1-1/64)).eventually_ge_atTop e⁻¹] with n n1 v
  have np:0<n:=by linarith
  rw [Real.rpow_sub np,Real.rpow_one,le_div_iff₀ (by positivity)] at v
  exact (inv_mul_le_iff₀ ep).mp v

theorem freq_integration (k:ℕ) {e:ℝ} (ep:0<e) (eu:e≤1) {κ c:ℝ}(kp:0<κ)(cp:0<c):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β A B U:ℝ}, n⁻¹≤β→0≤A→0≤B→0≤U→
    ∀(F R:V k→ℂ),Measurable F→Measurable R→(∀x,‖F x‖≤A)→
     (∀ξ, 1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)→
       ‖F ξ-R ξ‖≤U*β*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     (∀ξ,(∀j,|ξ j|≤e*n)→‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
     (∀ξ, ‖R ξ‖≤B*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     let σ:=sigma k e n
     (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*(U+A+B)*β :=by
  obtain ⟨C,hC,base⟩:=variable_volume k kp cp
  let Vc:=(sqrt (2*π))⁻¹^k*(2*k)
  have vp:0≤Vc:=by dsimp [Vc];positivity
  refine ⟨C+Vc,by linarith,?_⟩
  filter_upwards [base,eventually_ge_atTop (1:ℝ),radius_eventually ep,gaussian_small k] with n dn n1 cutoff paid
  intro β A B U βb ap bp up F R mf mr fb low far ref σ
  let T:=e*n
  have np:0<n:=by linarith
  have tp:0<T:=by dsimp [T];positivity
  have sp:0<σ:=(sigma_bounds ep eu np paid.1).1
  have βp:0≤β:=(inv_pos.mpr np).le.trans βb
  have lp(ξ:V k)(h:1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)):∀j,|ξ j|≤T:=by
    intro j
    have sq:(ξ j)^2≤∑i,(ξ i)^2:=Finset.single_le_sum (fun i _=>sq_nonneg (ξ i)) (Finset.mem_univ j)
    have a:|ξ j|≤sqrt (∑i,(ξ i)^2):=Real.le_sqrt_of_sq_le (by rwa [sq_abs])
    have b:n^(1/64:ℝ)≤T:=cutoff
    linarith
  have ll:=dn (H:=1) βb (by norm_num) ap bp up (clipped T F) R
    (by intro ξ h;rw [clipped,if_pos (lp ξ h)];simpa using low ξ h)
    (by intro ξ;by_cases hx:∀j,|ξ j|≤T
        · rw [clipped,if_pos hx];exact far ξ hx
        · rw [clipped,if_neg hx,norm_zero];positivity) ref σ (sigma_bounds ep eu np paid.1).2.1
  simp only [one_pow,mul_one] at ll
  let G:=polyCost 8 κ
  have ub(ξ):‖R ξ‖≤B*G:=by
    let v:=∑j,(ξ j)^2
    have vn:0≤v:=Finset.sum_nonneg (fun j _=>sq_nonneg (ξ j))
    have s:1+sqrt v≤2+v:=by nlinarith [sq_nonneg (sqrt v-1),sq_sqrt vn]
    have l:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s 8) (exp_pos (-κ*v)).le
    have p:exp (-(κ/2)*v)≤1:=exp_le_one_iff.mpr (by nlinarith only [mul_nonneg kp.le vn])
    have b0:0≤G:=by dsimp [G,polyCost];positivity
    have ln:=l.trans ((poly_gaussian kp vn 8).trans (mul_le_of_le_one_right b0 p))
    exact (ref ξ).trans ((by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ln bp): B*(1+sqrt v)^8*exp (-κ*v)≤B*G)
  have charge:=tail_payment F R mf mr sp tp fb ub
  let X:=(sqrt (2*π)*σ)⁻¹^k
  have xp:0≤X:=by dsimp [X];positivity
  have cost:X*((freq k).real {y | ∃j,T < |σ⁻¹*y j|}) ≤Vc*n⁻¹ :=by
    have id:σ⁻¹*radiusK k n≤T:=by
      have l:0<radiusK k n:=zero_lt_one.trans_le paid.1
      dsimp [σ,sigma,T];rw [inv_div,div_mul_cancel₀ _ l.ne']
    have tail:=gaussian_payment k (inv_pos.mpr sp) (radiusK k n) (zero_le_one.trans paid.1) id
    have b: X ≤ (sqrt (2*π))⁻¹^k*n^k:=by
      have u:σ⁻¹≤n:=by simpa using one_div_le_one_div_of_le (inv_pos.mpr np) (sigma_bounds ep eu np paid.1).2.1
      dsimp only [X];rw [mul_inv,mul_pow];gcongr
    apply (mul_le_mul b tail measureReal_nonneg (by positivity)).trans
    rw [show (sqrt (2*π))⁻¹^k*n^k*(2*k*exp (-(radiusK k n)^2/4))=Vc*(n^k*exp (-(radiusK k n)^2/4)) by dsimp [Vc];ring]
    exact mul_le_mul_of_nonneg_left paid.2 vp
  have fee:X*(A*((freq k).real {y | ∃j,T < |σ⁻¹*y j|}))≤ A*(Vc*β):=by
    rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (cost.trans (mul_le_mul_of_nonneg_left βb vp)) ap
  have m:=mul_le_mul_of_nonneg_left charge xp
  rw [mul_add] at m
  have vbound:A*(Vc*β)≤Vc*(U+A+B)*β:=by
    calc _=(Vc*β)*A:=by ring
         _≤(Vc*β)*(U+A+B):=mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg vp βp)
         _=_:=by ring
  exact m.trans ((add_le_add ll (fee.trans vbound)).trans_eq (by ring))
end SelfNormalized.ShortBand
end
end

/-! ## Comparison for two orientations -/

section
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped BigOperators Topology ENNReal
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open ShiftedInversion FixedDimension
open ProjectedSandwich (event)

/-- The branch where the odd cumulant can be exponentiated and the
complementary Gaussian-damped branch meet at β(1+‖ξ‖₂)⁶ of order one.
This remains uniform for discrete parents with fourth moment varying with n. -/
theorem two_short (k:ℕ) {e:ℝ} (ep:0<e)(eu:e≤1) {c K A B D:ℝ}(cp:0<c)(Kp:0<K)(ap:0≤A)(bp:0≤B)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β:ℝ},n⁻¹≤β→
    ∀(F R:V k→ℂ),Measurable F→Measurable R→(∀x,‖F x‖≤A)→
    (∀ξ,let u:=∑j,(ξ j)^2;let y:=1+sqrt u;
      K*β*y^6≤1→‖F ξ-R ξ‖≤D*β*y^6*exp (-c*u))→
    (∀ξ,(∀j,|ξ j|≤e*n)→‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
    (∀ξ,‖R ξ‖≤B*exp (-c*(∑j,(ξ j)^2))) →
    let σ:=sigma k e n
    (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*β:=by
  let U:=D+(A+B)*K
  have up:0≤U:=by dsimp [U];positivity
  obtain ⟨C,cc,fn⟩:=freq_integration k ep eu cp cp
  refine ⟨1+C*(U+A+B),by positivity,?_⟩
  filter_upwards [fn,eventually_ge_atTop (1:ℝ),radius_eventually ep] with n nbase n1 nc
  intro β bb F R mf mr fb low far ref σ
  have np:0<n:=by linarith
  have βp:0≤β:=(inv_pos.mpr np).le.trans bb
  have bd(ξ:V k)(h:1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)):
      ‖F ξ-R ξ‖≤U*β*(1+sqrt (∑j,(ξ j)^2))^8*exp (-c*(∑j,(ξ j)^2)):=by
    let E:=∑j,(ξ j)^2;let y:=1+sqrt E
    have e0:0≤E:=sum_nonneg (fun j _=>sq_nonneg (ξ j))
    have y1:1≤y:=by dsimp [y];linarith only [sqrt_nonneg E]
    have y0:0≤y:=zero_le_one.trans y1
    have yu:y^6≤y^8:=pow_le_pow_right₀ y1 (by norm_num)
    have e1:E≤n:=by
      have b:sqrt E≤n^(1/64:ℝ):=by linarith only [h]
      have v:=pow_le_pow_left₀ (sqrt_nonneg E) b 2
      rw [sq_sqrt e0,←rpow_mul_natCast np.le] at v
      simpa only [rpow_one] using v.trans (rpow_le_rpow_of_exponent_le n1 (by norm_num :(1/64:ℝ)*(2:ℕ)≤1))
    have jn:∀j,|ξ j|≤e*n:=by
      intro j
      have v:|ξ j|≤sqrt E:=le_sqrt_of_sq_le (by rw [sq_abs];exact single_le_sum (fun l _=>sq_nonneg (ξ l)) (mem_univ j))
      have b:sqrt E≤n^(1/64:ℝ):=by linarith only [h]
      exact (v.trans b).trans nc
    change ‖F ξ-R ξ‖≤U*β*y^8*exp (-c*E)
    by_cases small:K*β*y^6≤1
    · have d:D≤U:=by dsimp [U];linarith only [mul_nonneg (add_nonneg ap bp) Kp.le]
      exact (low ξ small).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right d βp) yu (by positivity) (by positivity)) (exp_pos _).le)
    · have ss:1≤K*β*y^6:=(lt_of_not_ge small).le
      have hfar:=far ξ jn;change ‖F ξ‖≤A*exp (-c*min E n) at hfar;rw [min_eq_left e1] at hfar
      have v:=add_le_add hfar (ref ξ)
      have huge:A+B≤U*β*y^8:=by
        have u:(A+B)*K≤U:=by unfold U;linarith
        calc _ ≤ (A+B)*(K*β*y^6):=(le_mul_of_one_le_right (add_nonneg ap bp) ss)
             _ = ((A+B)*K)*β*y^6:=by ring
             _ ≤_:=mul_le_mul (mul_le_mul_of_nonneg_right u βp) yu (by positivity) (by positivity)
      apply (norm_sub_le ..).trans;apply v.trans
      change A*exp (-c*E)+B*exp (-c*E)≤_
      rw [←add_mul];exact mul_le_mul_of_nonneg_right huge (exp_pos _).le
  have base:=nbase bb ap bp up F R mf mr fb bd far (fun ξ=>by
    apply (ref ξ).trans;apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_mul_of_one_le_right bp (one_le_pow₀ (by linarith only [sqrt_nonneg (∑j,(ξ j)^2)])))
  exact base.trans (mul_le_mul_of_nonneg_right (by linarith) βp)

/-- Converting the paid Fourier integral into the actual mixed open/closed
orthant probability. The budget β includes the fourth moment contribution and the smoothing
cost for every fixed k and every nonnegative orthant corner. -/
theorem short_orthant {k}(P G:Measure (V k))[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (gm:∀j,G.map (fun x=>x j)=gaussianReal 0 1)(t:V k)(tan:0≤∑j,t j)(s:Fin k→Bool)
    (im:Integrable (fun x=>exp (dot 1 x)) P)(ig:Integrable (fun x=>exp (dot 1 x)) G)
    {n β C:ℝ}(n1:1≤n){e:ℝ}(ep:0<e)(eu:e≤1)(ln:1≤radiusK k n)
    (sm:(1+(k:ℝ))*(feeK k e)*price n≤1/2)
    (tail:exp (-(radiusK k n)^2/4)≤n⁻¹)(pay:price n≤β)(bb:n⁻¹≤β)(cp:0≤C)
    (paid:let σ:=sigma k e n;(sqrt (2*π)*σ)⁻¹^k*
      (∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G (fun _=>1) id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ C*β):
    |P.real (event s t)-G.real (event s t)|≤
      (exp ((k:ℝ)/2)*C*exp 1+4*(k:ℝ)+(k:ℝ)*(4*(sqrt (2*π))⁻¹)*(feeK k e))*β:=by
  let σ:=sigma k e n
  let d:=σ*radiusK k n
  have np:0<n:=by linarith
  obtain ⟨sp,_,ds⟩:=sigma_bounds ep eu np ln
  change 0<σ at sp
  change d≤(feeK k e)*price n at ds
  have lp:0<radiusK k n:=by linarith
  have dp:0<d:=mul_pos sp lp
  have b0:0≤β:=(inv_nonneg.mpr np.le).trans bb
  have sc:(1+(k:ℝ))*d≤1/2:=(mul_le_mul_of_nonneg_left ds (by positivity)).trans (by rw [←mul_assoc];exact sm)
  have kd:(k:ℝ)*d≤1/2:=by linarith
  have su:σ≤1:=by linarith [show σ≤d from le_mul_of_one_le_right sp.le ln,mul_nonneg (Nat.cast_nonneg k) dp.le]
  let Z:=(freq k).real {y | ∃j,d < |σ*y j|}
  have tt:Z≤2*k*β:=(gaussian_payment k sp _ lp.le le_rfl).trans
    (mul_le_mul_of_nonneg_left (tail.trans bb) (by positivity))
  have ih:1≤1+∑j,t j:=by linarith
  have f:=short_desmooth P G gm (fun _=>1) measurable_const (memLp_const _) rfl t s 0 dp sp
    (zero_le_one' ℝ) ih tan (mul_nonneg cp b0) kd im (by simpa using ig) (by simpa [σ] using paid)
  have gp:(∫x in event s t,(1:ℝ) ∂G)=G.real (event s t):=by simp
  simp only [gp,one_pow,one_mul,pow_zero,Nat.factorial_zero,Nat.cast_one] at f
  have ee:exp (σ^2*k/2)≤exp ((k:ℝ)/2):=by
    have ww:σ^2≤1:=pow_le_one₀ sp.le su
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ww (Nat.cast_nonneg k)) (by norm_num:(0:ℝ)≤2))
  have u:=mul_le_mul_of_nonneg_right ee (show 0≤C*β by positivity)
  have u':=mul_le_mul_of_nonneg_right u (exp_pos 1).le
  have l:=mul_le_mul_of_nonneg_left (ds.trans (mul_le_mul_of_nonneg_left pay (fee_nonneg k ep)))
    (show 0≤(k:ℝ)*(4*(sqrt (2*π))⁻¹) by positivity)
  apply f.trans
  dsimp [Z] at tt
  linarith only [u',tt,l]
end SelfNormalized.ShortBand
end
end

/-! ## Cancellation under simultaneous reflection -/

section
open MeasureTheory ProbabilityTheory Real Complex Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open ShiftedInversion Cramer
open ProjectedSandwich (event factorLaw)

/-- Primitive finite-band linearized-orthant theorem. A single centered X is
perturbed by hD, with D allowed quadratic size and arbitrary dependence on X.
The two probabilities are the actual iid laws of opposite linear orientations.
All constants are uniform over fourth moments, which can grow through β/h²,
empirical discreteness, and the thresholds. -/
theorem paired_short (k:ℕ){ε:ℝ}(pe:0<ε)(ue:ε≤1){J B M b ρ κ K:ℝ}
    (jp:1≤J)(Bp:0≤B)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X D:Ω→V k)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){β:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=ε*sqrt (n:ℝ)
    let W:=fun sg:ℝ=>physicalRow X D sg h
    Measurable X→Measurable D→Measurable r→(n:ℝ)⁻¹≤β→price n≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) → (∀x,‖D x‖≤J*r x^2) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,Integrable (fun x=>X x j) μ)→(∀j,Integrable (fun x=>D x j) μ)→
    (∀j,∫x,X x j ∂μ=0)→(∀j,∫x,D x j ∂μ=0)→
    (∀i j,Integrable (fun x=>X x i*X x j) μ)→
    (∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→(∀j,(A*A.transpose) j j=1)→
    (∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)→
    (∀sg:ℝ, |sg|=1→∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad (W sg) t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),0≤∑j,t j→
    |((transformedLaw (n:=n) μ (W 1)).real (event s t)+
      (transformedLaw (n:=n) μ (W (-1))).real (event s t))/2-
      (factorLaw A).real (event s t)|≤C*β:=by
  let K₀:=centralConstant B ((k:ℝ)*(B+J*B^2)) ((k:ℝ)*J) M
  let A₀:=tiltAmp k J B M
  let B₀:=Real.exp (K*k/2)
  let c₀:=tiltDamp k J B b ρ
  let c:=min c₀ (κ/2)
  let D₀:=B₀*((20*Real.exp 1+1)*K₀^2)
  have Jp:0≤J:=zero_le_one.trans jp
  have l0:0<K₀:=by
    dsimp [K₀,centralConstant,rowRemainder];positivity
  have a0:0≤A₀:=(Real.exp_pos _).le
  have b0:0≤B₀:=(Real.exp_pos _).le
  have d0:0≤D₀:=by dsimp [D₀];positivity
  have cp:0<c:=lt_min (tiltDamp_pos k Jp Bp bp r0 r1) (by linarith)
  obtain ⟨Vcost,Vp,rate⟩:=two_short k pe ue (K:=16*K₀^2) cp (by positivity) a0 b0 d0
  let C:=Real.exp ((k:ℝ)/2)*Vcost*Real.exp 1+4*(k:ℝ)+(k:ℝ)*(4*(sqrt (2*π))⁻¹)*(feeK k ε)
  have Cpos:0<C:=by dsimp [C,feeK];positivity
  refine ⟨C,Cpos,?_⟩
  have cut:∀ᶠ x:ℝ in atTop,2*b≤ε*sqrt x:=by
    filter_upwards [eventually_ge_atTop ((2*b/ε)^2)] with x hx
    rw [mul_comm ε,←div_le_iff₀ pe]
    exact le_sqrt_of_sq_le hx
  have small:∀ᶠ x:ℝ in atTop,(1+(k:ℝ))*(feeK k ε)*price x≤1/2:=by
    have h:=price_small.const_mul ((1+(k:ℝ))*(feeK k ε))
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have cast:=tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [cast.eventually rate,cast.eventually cut,eventually_ge_atTop (1:ℕ),
      cast.eventually (gaussian_small k),cast.eventually small] with n nrate d2 n1 g kfit

  intro Ω _ μ _ X D r A β h L W xm dm rm bb pay bnd xb db m2 m4 ix ixd xc dc xi cov diag ss ann s t ts
  have hn:0<n:=by omega
  have np:1≤(n:ℝ):=by exact_mod_cast n1
  have tail:Real.exp (-(radiusK k n)^2/4)≤(n:ℝ)⁻¹:=
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ np)).trans g.2
  let P:=fun sg=>transformedLaw (n:=n) μ (W sg)
  let G:=factorLaw A
  have sides(sg:ℝ)(su:|sg|=1):IsProbabilityMeasure (P sg) ∧ Integrable (fun x=>Real.exp (dot 1 x)) (P sg) ∧
      (∀ξ,‖transform (P sg) (fun _=>1) id 1 ξ‖≤A₀) ∧
      (∀ξ,‖ξ‖≤L*sqrt n→‖transform (P sg) (fun _=>1) id 1 ξ‖≤A₀*Real.exp (-c₀*min (rowEnergy ξ) n)):=
    actual_side_fourier μ X D xm dm r rm sg su Jp Bp bp r0 r1 d2 n hn ix ixd xc dc bnd xb db m2 (ann sg su)
  obtain ⟨ppr,pi',pall,pfar⟩:=sides 1 (by norm_num)
  obtain ⟨mpr,mi',mall,mfar⟩:=sides (-1) (by norm_num)
  letI :=ppr;letI:=mpr
  let Q:=mixLaws (P 1) (P (-1))
  haveI:IsProbabilityMeasure Q:=inferInstanceAs (IsProbabilityMeasure (mixLaws (P 1) (P (-1))))
  haveI:IsProbabilityMeasure G:=inferInstanceAs (IsProbabilityMeasure (factorLaw A))
  let F:=transform Q (fun _=>1) id 1
  let R:=transform G (fun _=>1) id 1
  have sumF(ξ):F ξ=pairTransform (n:=n) μ X D ξ:=transform_mixture (P 1) (P (-1)) 1 ξ pi' mi'
  have full(ξ):‖F ξ‖≤A₀:=by rw [sumF];exact norm_pair_le (pall ξ) (mall ξ)
  have low(ξ:V k):
      let e:=∑j,(ξ j)^2;let y:=1+sqrt e
      16*K₀^2*β*y^6≤1→‖F ξ-R ξ‖≤D₀*β*y^6*Real.exp (-c*e):=by
    intro e y sm;rw [sumF];exact actual_pair_central μ X D xm dm r rm A jp Bp mp (min_le_right ..) n hn bb ix ixd xc dc xi cov ss bnd xb db m2 m4 ξ sm
  have far(ξ:V k)(q:∀j,|ξ j|≤ε*n):‖F ξ‖≤A₀*Real.exp (-c*min (rowEnergy ξ) n):=by
    have test:‖ξ‖≤L*sqrt n:=by
      rw [show L*sqrt n=ε*n by dsimp [L];rw [mul_assoc,←sq,sq_sqrt (Nat.cast_nonneg _)]]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        (show ∀j,‖ξ j‖≤ε*n by simpa [Real.norm_eq_abs] using q)
    rw [sumF]
    have ff:=norm_pair_le (pfar ξ test) (mfar ξ test)
    apply ff.trans;apply mul_le_mul_of_nonneg_left _ a0;apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₀ (κ/2)) (le_min (energy_nonneg ξ) (Nat.cast_nonneg n))]
  have rg(ξ):‖R ξ‖≤B₀*Real.exp (-c*rowEnergy ξ):=by
    apply (gaussian_contour_damping A ss ξ).trans;apply mul_le_mul_of_nonneg_left _ b0;apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₀ (κ/2)) (energy_nonneg ξ)]
  have paid:=nrate bb F R (transform_measurable Q 1) (transform_measurable G 1) full low far rg
  have result:=short_orthant Q G (ProjectedSandwich.factorLaw_marginal A diag)
    t ts s (mix_integrable (P 1) (P (-1)) pi' mi') (gaussian_tilt_integrable A 1) np pe ue g.1 kfit tail pay bb Vp.le paid
  change |(mixLaws (P 1) (P (-1))).real (event s t)-G.real (event s t)|≤C*β at result
  rw [mix_real] at result
  exact result
end SelfNormalized.ShortBand
end
end

/-! ## Crossings from two independent half samples -/

section
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open EmpiricalMarks EmpiricalActual EmpiricalBand

/-- A noise floor w can be chosen at the available frequency scale. -/
def Adequate (m:ℕ) (R w:ℝ): Prop :=
  (m:ℝ)⁻¹ ≤ w ∧ log (m:ℝ) ≤ 4*(w*(R*sqrt m))

theorem floor_cost (m:ℕ) (hm:0<m) {c b R w:ℝ} (cp:0<c) (bp:0<b)
    (cover:Adequate m R w):
    Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(w*(R*sqrt (m:ℝ))))≤
      ((c*b^2)⁻¹+2*Real.exp 8)*w:=by
  have np:0<(m:ℝ):=by exact_mod_cast hm
  have x:0<c*((m:ℝ)*b^2):=by positivity
  have e1:Real.exp (-c*((m:ℝ)*b^2))≤(c*b^2)⁻¹/(m:ℝ):=by
    rw [neg_mul,Real.exp_neg]
    have bnd:c*((m:ℝ)*b^2)≤Real.exp (c*((m:ℝ)*b^2)):=by linarith [Real.add_one_le_exp (c*((m:ℝ)*b^2))]
    apply (inv_anti₀ x bnd).trans_eq
    field_simp;ring
  have ez:(m:ℝ)≤Real.exp (4*(w*(R*sqrt (m:ℝ)))):=(exp_log np).symm.le.trans (exp_le_exp.mpr cover.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left cover.1 (by positivity))
  rw [←div_eq_mul_inv,add_div]
  exact add_le_add e1 (div_le_div_of_nonneg_left (by positivity) np ez)
theorem short_half_strip {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(fm:Measurable f)(m:ℕ)(hm:0<m){h R w₀:ℝ},1/2≤h*sqrt (m:ℝ)→
    2*b≤R→Adequate m R w₀→(∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    ∀a w:ℝ,0≤w→(Measure.pi (fun _:Fin m=>μ)).real {x| |h*(∑i,f (x i))-a|≤w}≤C*(w+w₀):=by
  let c:=(1-ρ^2)/(8*b^2)
  let A:=Real.exp (1/2)*(Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/c)
  let B:=Real.exp (1/2)*((c*b^2)⁻¹+2*Real.exp 8)
  have cp:0<c:=by dsimp [c];exact div_pos (by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]) (by positivity)
  have ap:0<A:=by dsimp [A];positivity
  have bp':0<B:=by dsimp [B];positivity
  refine ⟨4*A+B,by positivity,?_⟩
  intro Ω _ μ _ f fm m hm h R w₀ scale bR mR gap a w wp
  let η:=μ.map f
  letI:IsProbabilityMeasure η:=isProbabilityMeasure_map fm.aemeasurable
  let P:=Measure.pi (fun _:Fin m=>μ)
  have np:0<(m:ℝ):=by exact_mod_cast hm
  have w0:0<w₀:=(inv_pos.mpr np).trans_le mR.1
  let s:=h*sqrt (m:ℝ)
  have sp:0<s:=by dsimp [s];linarith
  let z:=w/s
  have zp:0≤z:=div_nonneg wp sp.le
  have z2:z≤2*w:=by
    apply (div_le_iff₀ sp).2
    change 1/2≤s at scale
    nlinarith only [mul_le_mul_of_nonneg_right scale wp]
  have hp:MeasurePreserving (numerator (m:=m) f) P (sumLaw η m):=by
    have pr (_:Fin m):MeasurePreserving f μ η:=⟨fm,rfl⟩
    have pz:MeasurePreserving (rawU (n:=m)) (Measure.pi (fun _:Fin m=>η)) (sumLaw η m):=⟨by unfold rawU;fun_prop,rfl⟩
    exact pz.comp (measurePreserving_pi (fun _:Fin m=>μ) (fun _:Fin m=>η) (f:=fun _=>f) pr)
  have gp(t:ℝ)(lo:b≤|t|)(hi:|t|≤R):‖charFun η t‖≤ρ:=by
    dsimp [η];rw [charFun_apply_real,integral_map fm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    simpa only [Cramer.phi,Complex.ofReal_mul] using gap t lo hi
  let T:={x:ℝ| |x+(-(a/s))-(0:ℝ)|≤z}
  have mt:MeasurableSet T:=by unfold T;apply measurableSet_le _ measurable_const;fun_prop
  have inc:{x:Fin m→Ω| |h*(∑i,f (x i))-a|≤w}⊆numerator f ⁻¹' T:=by
    intro x hx;change |numerator f x + -(a/s)-0|≤z
    have y:s*numerator f x=h*(∑i,f (x i)):=by
      unfold s numerator;field_simp [ne_of_gt (sqrt_pos.2 np)];ring
    have eq:numerator f x+ -(a/s)-0=(h*(∑i,f (x i))-a)/s:=by
      rw [←y];field_simp;ring
    rw [eq,abs_div,abs_of_pos sp];exact div_le_div_of_nonneg_right hx sp.le
  have u:=scalar_iid_moving_strip η m hm b R ρ bp bR r0 r1 gp (fun _=>0) 0 (-(a/s)) z (w₀)
    (by norm_num) (by norm_num) zp (by positivity) (by intros;simp)
  have fl:=floor_cost m hm cp bp mR
  apply (measureReal_mono (μ:=P) inc).trans
  have eqm:P.real (numerator f ⁻¹' T)=(sumLaw η m).real T:=by
    rw [←hp.map_eq,map_measureReal_apply hp.measurable mt]
  rw [eqm]
  apply u.trans
  change Real.exp (1/2)*((sqrt (2*π))⁻¹*((2*z/(1-0)+w₀)*sqrt (π/c))+Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(w₀*(R*sqrt (m:ℝ)))))≤_
  have eq:Real.exp (1/2)*((sqrt (2*π))⁻¹*((2*z/(1-0)+w₀)*sqrt (π/c))+Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(w₀*(R*sqrt (m:ℝ)))))=
      A*(2*z+w₀)+Real.exp (1/2)*(Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(w₀*(R*sqrt (m:ℝ))))):=by dsimp [A];ring
  rw [eq]
  have bfl:=mul_le_mul_of_nonneg_left fl (Real.exp_pos (1/2)).le
  rw [show Real.exp (1/2)*((((c*b^2)⁻¹+2*Real.exp 8)*w₀))=B*w₀ by dsimp [B];ring] at bfl
  nlinarith only [mul_le_mul_of_nonneg_left z2 ap.le,bfl,mul_nonneg ap.le (w0.le),mul_nonneg bp'.le wp,
    show Real.exp (1/2)*(((c*b^2)⁻¹+2*Real.exp 8)*w₀)=B*w₀ by dsimp [B];ring]

end SelfNormalized.ShortBand
end

open MeasureTheory ProbabilityTheory Finset Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open EmpiricalMarks ShiftedInversion
variable {Ω:Type*}[MeasurableSpace Ω] {k:ℕ}

theorem scaled_short {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(m l:ℕ)(hm:0<m)(hl:0<l)(h R w₀:ℝ)(f:Ω→ℝ)(fm:Measurable f)
    (wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ)(a:ℝ),
    let P:=Measure.pi (fun _:Fin m=>μ)
    let Q:=Measure.pi (fun _:Fin l=>μ)
    (1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→Adequate m R w₀→Adequate l R w₀→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (P.prod Q).real {z| |h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))-a|≤wx z.1+wy z.2}≤
    2*C*((∫x,wx x ∂P)+(∫y,wy y ∂Q)+w₀+w₀):=by
  obtain ⟨C,cp,u⟩:=short_half_strip bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ m l hm hl h R w₀ f fm wx wy a P Q ms ls bR mR lR gap xm ym xi yi xp yp
  let e:=C*(w₀+w₀)
  have sm(a w:ℝ)(wp:0≤w):P.real {x| |h*(∑i,f (x i))-a|≤w}≤C*w+e:=by
    apply (u μ f fm m hm ms bR mR gap a w wp).trans
    dsimp [e];nlinarith only [mul_nonneg cp.le ((inv_nonneg.mpr (Nat.cast_nonneg l)).trans lR.1)]
  have sl(a w:ℝ)(wp:0≤w):Q.real {x| |h*(∑i,f (x i))-a|≤w}≤C*w+e:=by
    apply (u μ f fm l hl ls bR lR gap a w wp).trans
    dsimp [e];nlinarith only [mul_nonneg cp.le ((inv_nonneg.mpr (Nat.cast_nonneg m)).trans mR.1)]
  apply (unequal_face_charge P Q _ _ _ wx wy a C e (by fun_prop) (by fun_prop) xm ym xi yi xp yp (fun _ _ h=>h) sm sl).trans_eq
  dsimp [e];ring

end SelfNormalized.ShortBand
end

open MeasureTheory ProbabilityTheory Finset Set Real
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open ShiftedInversion
variable {Ω:Type*}[MeasurableSpace Ω]

private theorem bad_on_half {X:Type*}[MeasurableSpace X](P:Measure X)[IsProbabilityMeasure P]
    (f:X→ℝ)(fi:Integrable f P)(fp:∀x,0≤f x){r:ℝ}(rp:0<r):
    P.real {x|r≤f x}≤(∫x,f x ∂P)/r:=by
  apply (le_div_iff₀ rp).2;rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all P fp) fi r

/-- From a local Taylor estimate to the crossing between the actual and affine decisions,
no regularity of the fitted cutoff off the good scatter neighborhood is
needed. Arbitrary data-dependent additional widths, including quantile fit,
are allowed whenever they split across the two independent half samples. -/
theorem mark_crossing_short {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀{k m l:ℕ}(hm:0<m)(hl:0<l)(h R w₀:ℝ)(f:Ω→ℝ)(fm:Measurable f)(Y:Ω→V k),
    ∀(ym:Measurable Y)(yi:∀j,MemLp (fun x=>Y x j) 2 μ)(yc:∀j,∫x,Y x j ∂μ=0)
    (a H δ:ℝ)(E:Set ((Fin m→Ω)×(Fin l→Ω)))(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let V:=h^4*((m:ℝ)+l)*∑j,∫x,(Y x j)^2 ∂μ
    0≤H→0<δ→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→Adequate m R w₀→Adequate l R w₀→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (∀x y,(x,y)∈E→
      let e:=∑j,(blockMark h Y x j+blockMark h Y y j)^2
      e≤δ^2→ |h*(∑i,f (x i))+h*(∑i,f (y i))-a|≤H*e+wx x+wy y)→
    (P.prod Q).real E≤4*V/δ^2+2*C*(2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q)+w₀+w₀):=by
  obtain ⟨C,cp,uc⟩:=scaled_short bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ k m l hm hl h R w₀ f fm Y ym yi yc a H δ E wx wy P Q V hp dp ms ls bR mR lR gap xm ym' xi yi' xp yp incl
  let X:=blockSize h Y (m:=m);let Z:=blockSize h Y (m:=l)
  let u:=fun x=>2*H*X x+wx x;let v:=fun y=>2*H*Z y+wy y
  obtain ⟨mX,iX,vX⟩:=blockSize_moments μ h Y ym yi yc m hm
  obtain ⟨mZ,iZ,vZ⟩:=blockSize_moments μ h Y ym yi yc l hl
  change (∫x,X x ∂P)=_ at vX;change (∫y,Z y ∂Q)=_ at vZ
  have xpZ(x):0≤X x:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ypZ(y):0≤Z y:=sum_nonneg (fun _ _=>sq_nonneg _)
  have up(x):0≤u x:=add_nonneg (mul_nonneg (by positivity) (xpZ x)) (xp x)
  have vp(y):0≤v y:=add_nonneg (mul_nonneg (by positivity) (ypZ y)) (yp y)
  have mu:Measurable u:=(mX.const_mul _).add xm
  have mv:Measurable v:=(mZ.const_mul _).add ym'
  have iu:Integrable u P:=(iX.const_mul _).add xi
  have iv:Integrable v Q:=(iZ.const_mul _).add yi'
  let Bx:={x|δ^2/4≤X x};let By:={y|δ^2/4≤Z y}
  let A:={z:(Fin m→Ω)×(Fin l→Ω)| |h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))-a|≤u z.1+v z.2}
  have ss:E⊆(Prod.fst ⁻¹' Bx ∪ Prod.snd ⁻¹' By) ∪ A:=by
    rintro ⟨x,y⟩ ex
    by_cases Xbad:δ^2/4≤X x
    · exact Or.inl (Or.inl Xbad)
    by_cases Ybad:δ^2/4≤Z y
    · exact Or.inl (Or.inr Ybad)
    apply Or.inr
    have norm:=sum_mark_sq h Y x y
    change _≤2*(X x+Z y) at norm
    have gr: (∑j,(blockMark h Y x j+blockMark h Y y j)^2)≤δ^2:=by linarith
    have raw:=incl x y ex gr
    change _≤u x+v y;dsimp [u,v]
    nlinarith only [raw,mul_le_mul_of_nonneg_left norm hp]
  have halfX: (P.prod Q).real (Prod.fst ⁻¹' Bx)=P.real Bx:=by
    have p:MeasurePreserving Prod.fst (P.prod Q) P:=⟨measurable_fst,by simp⟩
    exact p.measureReal_preimage (measurableSet_le measurable_const mX).nullMeasurableSet
  have halfY: (P.prod Q).real (Prod.snd ⁻¹' By)=Q.real By:=by
    have p:MeasurePreserving Prod.snd (P.prod Q) Q:=⟨measurable_snd,by simp⟩
    exact p.measureReal_preimage (measurableSet_le measurable_const mZ).nullMeasurableSet
  have eX:=bad_on_half P X iX xpZ (show 0<δ^2/4 by positivity)
  have eY:=bad_on_half Q Z iZ ypZ (show 0<δ^2/4 by positivity)
  have strip:=uc μ m l hm hl h R w₀ f fm u v a ms ls bR mR lR gap mu mv iu iv up vp
  have z:(∫x,X x ∂P)+(∫y,Z y ∂Q)=V:=by rw [vX,vZ];dsimp [V];ring
  have ev: (∫x,u x ∂P)+(∫y,v y ∂Q)=2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q):=by
    dsimp [u,v];rw [integral_add (iX.const_mul _) xi,integral_add (iZ.const_mul _) yi',integral_const_mul,integral_const_mul]
    rw [←z];ring
  rw [ev] at strip
  apply (measureReal_mono ss).trans ((measureReal_union_le ..).trans ?_)
  apply (add_le_add (measureReal_union_le ..) strip).trans
  rw [halfX,halfY]
  apply add_le_add_right
  apply (add_le_add eX eY).trans_eq;rw [←z];ring

end SelfNormalized.ShortBand
end

open MeasureTheory ProbabilityTheory Real Metric Finset Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open CubeDensityChart Experiments Specification ShiftedInversion

private theorem decision_cross {Ω:Type*}(x:Ω)(z t A y:ℝ)(s:Bool)
    (hn:(WildFourier.face s t z ∧ ¬WildFourier.face s A y) ∨ (WildFourier.face s A y ∧ ¬WildFourier.face s t z)):
    |y-A|≤|t-z+(y-A)|:=by
  cases s <;> simp only [WildFourier.face,Bool.false_eq_true,if_false,if_true,not_le,not_lt] at hn <;>
    rcases hn with ⟨b,c⟩|⟨b,c⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (t-z+(y-A)),neg_le_abs (t-z+(y-A))]

/-- Physical crossing bound at the random sample scatter and sample mean.
On neither side is the fitted radius independent of the tested numerator.
The width may be taken zero for a Gaussian critical value or random for an
empirical lower quantile. -/
theorem fitted_crossing_short (p:ℕ){v κ K η B b ρ:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(j:Fin (p+1)):
    ∃δ H C:ℝ,0<δ ∧ 0≤H ∧ 0<C ∧ ∀s∈scatterClass (p+1) v κ K η B,
    ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→Vec (p+1))(xm:Measurable X)(x4:∀i,MemLp (fun y=>X y i) 4 μ)
    (ex:∀i,∫x,X x i ∂μ=0)(es:∀i j,∫x,X x i*X x j ∂μ=s.2.1 i j)
    {m l:ℕ}(hm:0<m)(hl:0<l)(h R w₀ sg:ℝ)(strict:Bool),
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let Y:=markRows X s.2.1;let L:=fderiv ℝ (fittedGaussianFace j) (faceBase s)
    let f:=fun z=>sg*X z j-h*L (squarePart (Y z))
    let u:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,sg*X (x i) j)+h*(∑i,sg*X (y i) j)
    let z:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,f (x i))+h*(∑i,f (y i))
    let a:=sqrt (s.2.1 j j)*factorRadius (Matrix.of s.1) s.2.2
    let V:=h^4*((m:ℝ)+l)*∑i,∫x,(Y x i)^2 ∂μ
    (h^2*((m:ℝ)+l)=1)→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→Adequate m R w₀→Adequate l R w₀→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    ∀(cut:(Fin m→Ω)×(Fin l→Ω)→ℝ)(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (∀x y,let q:=blockMark h Y x+blockMark h Y y
      (∑j,(q j)^2)≤δ^2→|cut (x,y)-fittedGaussianFace j (rawScatter h X x y,rawMean h X x y,s.2.2)|≤wx x+wy y)→
    (P.prod Q).real ({w|WildFourier.face strict (cut w) (u w.1 w.2)}∆{w|WildFourier.face strict a (z w.1 w.2)})≤
      4*V/δ^2+2*C*(2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q)+w₀+w₀):=by
  obtain ⟨δ,H,dp,hp,smooth⟩:=fitted_gaussian_face_taylor p (B:=B) vp kp Kp ep j
  obtain ⟨C,cp,cross⟩:=mark_crossing_short bp r0 r1
  refine ⟨δ,H,C,dp,hp,cp,?_⟩
  intro s hs Ω _ μ _ X xm x4 ex es m l hm hl h R w₀ sg strict P Q Y L f u z a V nh ms ls bR mR lR gap cut wx wy wm vm wi vi wp vp' cap
  have ym:=rawMark_meas X s.2.1 xm
  obtain ⟨yi,yc⟩:=squareMark_i μ X s.2.1 xm x4 ex es
  have fm:Measurable f:=by
    have mp:Measurable (@squarePart (p+1)):=by unfold squarePart unpackMat;fun_prop
    exact (measurable_const.mul ((measurable_pi_apply j).comp xm)).sub (measurable_const.mul (L.continuous.measurable.comp (mp.comp ym)))
  apply cross μ hm hl h R w₀ f fm Y ym yi yc a H δ _ wx wy hp dp ms ls bR mR lR gap wm vm wi vi wp vp'
  intro x y ev e small
  let q:=blockMark h Y x+blockMark h Y y
  have norm:=unpack_norm (p:=p+1) q
  change ‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖^2≤e at norm
  have nle:‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖≤δ:= (sq_le_sq₀ (norm_nonneg _) dp.le).1 (norm.trans small)
  have eq:=fitted_inputs h nh X s x y
  have t:|fittedGaussianFace j (faceBase s+(unpackMat q,unpackVec q,0))-a-L (unpackMat q,0,0)|≤H*‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖^2:=(smooth s hs).2 _ _ nle
  change faceBase s+(unpackMat q,unpackVec q,0)=_ at eq
  rw [eq] at t
  let F:=fittedGaussianFace j (rawScatter h X x y,rawMean h X x y,s.2.2)
  change |F-a-L (unpackMat q,0,0)|≤_ at t
  have cc:=cap x y small
  have zz:z x y=u x y-L (unpackMat q,0,0):=affine_block_algebra h sg (fun v=>X v j) Y L x y
  have dd:=decision_cross (x,y) (u x y) (cut (x,y)) a (z x y) strict ev
  change |z x y-a|≤_
  have dc:cut (x,y)-u x y+(z x y-a)=(cut (x,y)-F)+(F-a-L (unpackMat q,0,0)):=by rw [zz];ring
  rw [dc] at dd
  have hh:=dd.trans ((abs_add_le ..).trans (add_le_add cc t))
  nlinarith only [hh,mul_le_mul_of_nonneg_left norm hp]

end SelfNormalized.ShortBand
end
end

/-! ## Perturbing a linear row by the derivative of the fitted scatter -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open CubeDensityChart Specification Experiments

variable {Ω:Type*} [MeasurableSpace Ω] {p k n:ℕ} {b ρ H M U B:ℝ}
def Linear (μ:Measure Ω) (X:Ω→V p) (b ρ:ℝ):Prop:=
  ∀ {k:ℕ} (ι:Fin k↪Fin p) (e z:V k), (∀i,|e i|=1) → b≤‖z‖ →
    ‖Cramer.phi μ (linLoad (fun x i=>e i*X x (ι i)) z)‖≤ρ

def fraction (k:ℕ) (H M U ρ:ℝ) :=
  min 1 ((1-ρ)/(4*(1+k*H*(1+U)*M)))
def midpoint (ρ:ℝ):=(1+ρ)/2

theorem fraction_pos (k:ℕ) (hp:0≤H) (up:0≤U) (mp:0≤M) (r1:ρ<1):
    0<fraction k H M U ρ:=lt_min zero_lt_one (div_pos (sub_pos.mpr r1) (by positivity))

theorem phase_diff (u v:ℝ):
    ‖Complex.exp ((u:ℂ)*Complex.I)-Complex.exp ((v:ℂ)*Complex.I)‖≤2*|u-v|:=by
  by_cases small:|u-v|≤1
  · have e:‖((u-v:ℝ):ℂ)*Complex.I‖=|u-v|:=by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have a:=Complex.norm_exp_sub_one_le (e.trans_le small)
    rw [e] at a
    have b:Complex.exp ((u:ℂ)*Complex.I)-Complex.exp ((v:ℂ)*Complex.I)=
        (Complex.exp (((u-v:ℝ):ℂ)*Complex.I)-1)*Complex.exp ((v:ℂ)*Complex.I):=by
      rw [sub_mul,one_mul,←Complex.exp_add,Complex.ofReal_sub];ring_nf
    rwa [b,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact (norm_sub_le ..).trans (by simp only [Complex.norm_exp_ofReal_mul_I];linarith)

theorem perturb (μ:Measure Ω)[IsProbabilityMeasure μ] (f g r:Ω→ℝ) (mf:Measurable f)
    (mg:Measurable g) (ri:Integrable r μ) (cap:∀x,|f x-g x|≤r x) :
    ‖Cramer.phi μ f‖≤‖Cramer.phi μ g‖+2*(∫x,r x ∂μ):=by
  have ii (u:Ω→ℝ) (m:Measurable u):
      Integrable (fun x=>Complex.exp ((u x:ℂ)*Complex.I)) μ:=by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    exact ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le
  have p:=norm_sub_norm_le (Cramer.phi μ f) (Cramer.phi μ g)
  apply sub_le_iff_le_add'.mp
  apply p.trans
  unfold Cramer.phi
  rw [←integral_sub (ii f mf) (ii g mg),←integral_const_mul]
  exact norm_integral_le_of_norm_le (ri.const_mul 2)
    (ae_of_all _ (fun x=>(phase_diff _ _).trans (mul_le_mul_of_nonneg_left (cap x) (by norm_num))))

theorem short_gap (μ:Measure Ω)[IsProbabilityMeasure μ] (X:Ω→V p) (xm:Measurable X)
    (r:Ω→ℝ) (rm:Measurable r) (S:Entries p) (ι:Fin k↪Fin p)
    (e:V k) (L:Fin k→FaceSpace p→L[ℝ]ℝ)
    (hp:0≤H) (mp:0≤M) (up:0≤U) (r1:ρ<1) (hn:0<n)
    (su:∀i,|e i|=1) (lb:∀i,‖L i‖≤H) (sb:‖S‖≤U)
    (supp:∀x,1≤r x ∧ (sqrt (n:ℝ))⁻¹*r x≤B ∧ ‖X x‖≤r x)
    (m2:(n:ℝ)*(∫x,((sqrt (n:ℝ))⁻¹*r x)^2 ∂μ)≤M)
    (gap:Linear μ X b ρ) (z:V k) (lo:b≤‖z‖)
    (hi:‖z‖≤fraction k H M U ρ*sqrt n):
    ‖Cramer.phi μ (linLoad (fun x j=>e j*X x (ι j)-
      (sqrt (n:ℝ))⁻¹*L j (marker X S x)) z)‖≤midpoint ρ:=by
  let h:=(sqrt (n:ℝ))⁻¹
  let u:=fraction k H M U ρ
  let d:=(k:ℝ)*u*H*(1+U)
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have root:=sqrt_pos.mpr np
  have hp':0<h:=inv_pos.mpr root
  have pos:0<u:=fraction_pos k hp up mp r1
  have cap (x:Ω):r x≤B*sqrt n:=by
    rw [←div_le_iff₀ root,div_eq_inv_mul];exact (supp x).2.1
  have ri:Integrable (fun x=>r x^2) μ:=by
    apply (integrable_const ((B*sqrt n)^2)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (zero_le_one.trans (supp x).1) (cap x) _
  have ev:(∫x,r x^2 ∂μ)≤M:=by
    simp_rw [mul_pow,inv_pow,sq_sqrt np.le] at m2
    rw [integral_const_mul,←mul_assoc,mul_inv_cancel₀ np.ne',one_mul] at m2
    exact m2
  have m:=marker_meas X xm S
  let f:=linLoad (fun x j=>e j*X x (ι j)-h*L j (marker X S x)) z
  let g:=linLoad (fun x j=>e j*X x (ι j)) z
  have fm:Measurable f:=by unfold f linLoad;fun_prop
  have gm:Measurable g:=by unfold g linLoad;fun_prop
  have diff(x):|f x-g x|≤d*r x^2:=by
    simp only [f,g,linLoad,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have e1(i:Fin k):|z i*(e i*X x (ι i)-h*L i (marker X S x))-z i*(e i*X x (ι i))|≤
        u*H*(1+U)*r x^2:=by
      rw [mul_sub,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_pos hp']
      have va:|z i|≤u*sqrt n:=(norm_le_pi_norm z i).trans hi
      have vb:|L i (marker X S x)|≤H*((1+U)*r x^2):=( (L i).le_opNorm _).trans
        (mul_le_mul (lb i) (marker_bound X S r x (supp x).1 (supp x).2.2 up sb) (norm_nonneg _) hp)
      apply (mul_le_mul va (mul_le_mul_of_nonneg_left vb hp'.le) (by positivity) (by positivity)).trans_eq
      dsimp [h];field_simp;ring
    apply (Finset.sum_le_sum (fun i _=>e1 i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,d];ring
  have v:=perturb μ f g _ fm gm (ri.const_mul d) diff
  rw [integral_const_mul] at v
  apply v.trans
  have w:u*(4*(1+k*H*(1+U)*M))≤1-ρ:=(le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have z1:‖Cramer.phi μ g‖≤ρ:=gap ι e z su lo
  have et:=mul_le_mul_of_nonneg_left ev (show 0≤d by dsimp [d];positivity)
  dsimp [midpoint,d] at *
  linarith only [et,z1,w,pos]
end SelfNormalized.ShortBand
end
end

/-! ## Signed projections and finite inclusion-exclusion -/

section
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open Specification Experiments CubeDensityChart ShiftedInversion EmpiricalFrequency
open PolynomialBandShift (Frame features)
open ProjectedSandwich (factorLaw event)

/-- All Fourier, covariance projection, radial moment, and frequency premises
are connected to the actual original rows and the derivative of a fitted
quadratic scatter. The reference is the signed projection of the original
Gaussian law even when the tested coordinate set is proper. -/
theorem short_face (p k:ℕ){H B M U b ρ κ K:ℝ}
    (hp:0≤H)(Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(xm:Measurable X)(r:Ω→ℝ)(rm:Measurable r)(A:Matrix (Fin p) (Fin p) ℝ)
    (ι:Fin k↪Fin p)(e:V k)(L:Fin k→FaceSpace p→L[ℝ]ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    let S:Entries p:=A*A.transpose;let h:=(sqrt (n:ℝ))⁻¹
    let row:=fun (sg:ℝ) x j=>sg*e j*X x (ι j)-h*L j (marker X S x)
    (∀j,|e j|=1)→(∀j,‖L j‖≤H)→‖S‖≤U→
    (∀i,MemLp (fun x=>X x i) 4 μ)→(∀i,∫x,X x i ∂μ=0)→(∀i j,∫x,X x i*X x j ∂μ=S i j)→
    (∀j,S j j=1)→(∀z:V p,κ*rowEnergy z≤GaussianOrthant.bil S z z ∧ GaussianOrthant.bil S z z≤K*rowEnergy z)→
    (∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)→(n:ℝ)⁻¹≤β→
    (n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M→(n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β→
    Linear μ X b ρ → price n≤β →
    ∀(s:Fin k→Bool)(t:V k),0≤∑j,t j→
    |((transformedLaw (n:=n) μ (row 1)).real (event s t)+(transformedLaw (n:=n) μ (row (-1))).real (event s t))/2-
      ((factorLaw A).map (fun x j=>e j*x (ι j))).real (event s t)|≤C*β:=by
  let J:=1+H*(1+U)
  have jp:1≤J:=by dsimp [J];nlinarith only [mul_nonneg hp (show 0≤1+U by linarith)]
  have rp:0≤midpoint ρ:=by dsimp [midpoint];linarith
  have ru:midpoint ρ<1:=by dsimp [midpoint];linarith
  have fp:=fraction_pos k hp up mp r1
  obtain ⟨C,cp,est⟩:=paired_short k fp (min_le_left ..) jp Bp mp bp rp ru (K:=K) κp
  refine ⟨C,cp,?_⟩
  filter_upwards [est,eventually_ge_atTop 1] with n gen hn
  intro Ω _ μ _ X xm r rm A ι e L q F β S h row s1 lb sb x4 ex es diag spec supp bb m2 m4 gap pay s t ts
  let bandTop:=fraction k H M U ρ*sqrt n
  obtain ⟨D,gram,dg,ss,gl⟩:=certified_subface A ι e s1 diag spec
  let X₀:Ω→V k:=fun x j=>e j*X x (ι j)
  let Y₀:Ω→V k:=fun x j=> -(L j (marker X S x))
  have mx:Measurable X₀:=by unfold X₀;fun_prop
  have my:Measurable Y₀:=measurable_pi_lambda _ (fun j=>((L j).continuous.measurable.comp (marker_meas X xm S)).neg)
  have xc(j:Fin k):∫x,X₀ x j ∂μ=0:=by dsimp [X₀];rw [integral_const_mul,ex,mul_zero]
  have xi(j:Fin k):Integrable (fun x=>X₀ x j) μ:=((x4 (ι j)).integrable (by norm_num)).const_mul _
  have yi(j:Fin k):Integrable (fun x=>Y₀ x j) μ:=(marker_mean μ X xm S x4 ex es (L j)).1.neg
  have yc(j:Fin k):∫x,Y₀ x j ∂μ=0:=by dsimp [Y₀];rw [integral_neg,(marker_mean μ X xm S x4 ex es (L j)).2,neg_zero]
  have lp(j:Fin k):MemLp (fun x=>X₀ x j) 2 μ:=((x4 (ι j)).mono_exponent (by norm_num : (2:ENNReal)≤4)).const_mul _
  have ci(i j:Fin k):Integrable (fun x=>X₀ x i*X₀ x j) μ:=(lp i).integrable_mul (lp j)
  have cov(i j:Fin k):(∫x,X₀ x i*X₀ x j ∂μ)=(D*D.transpose) i j:=by
    have eq(x):X₀ x i*X₀ x j=(e i*e j)*(X x (ι i)*X x (ι j)):=by dsimp [X₀];ring
    simp_rw [eq];rw [integral_const_mul,es,gram]
  have xl(x):‖X₀ x‖≤r x:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (supp x).1)).2;intro j
    rw [show X₀ x j=e j*X x (ι j) by rfl,norm_mul,Real.norm_eq_abs (e j),s1,one_mul];exact (norm_le_pi_norm _ _).trans (supp x).2.2
  have yl(x):‖Y₀ x‖≤J*(r x)^2:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans jp) (sq_nonneg _))).2;intro j
    change ‖-(L j (marker X S x))‖≤_;rw [norm_neg]
    have a:=(L j).le_opNorm (marker X S x)
    have d:=mul_le_mul (lb j) (marker_bound X S r x (supp x).1 (supp x).2.2 up sb) (norm_nonneg _) hp
    apply a.trans (d.trans _);dsimp [J];nlinarith only [sq_nonneg (r x)]
  have eq(sg:ℝ):physicalRow X₀ Y₀ sg h=row sg:=by
    funext x j;dsimp [physicalRow,X₀,Y₀,row];ring
  have gp(sg:ℝ)(su:|sg|=1)(z:V k)(lo:b≤‖z‖)(hi:‖z‖≤bandTop):
      ‖Cramer.phi μ (linLoad (physicalRow X₀ Y₀ sg h) z)‖≤midpoint ρ:=by
    rw [eq]
    exact short_gap μ X xm r rm S ι (fun i=>sg*e i) L hp mp up r1 hn
      (fun i=>by rw [abs_mul,su,s1,one_mul]) lb sb supp m2 gap z lo hi
  have result:=gen μ X₀ Y₀ r D mx my rm bb pay (fun x=>⟨zero_le_one.trans (supp x).1,(supp x).2.1⟩) xl yl m2 m4 xi yi xc yc ci cov dg ss gp s t ts
  change |((transformedLaw (n:=n) μ (physicalRow X₀ Y₀ 1 h)).real _+
    (transformedLaw (n:=n) μ (physicalRow X₀ Y₀ (-1) h)).real _)/2-(factorLaw D).real _|≤_ at result
  rw [eq,eq,←gl] at result;exact result

end SelfNormalized.ShortBand
end

open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)
open ProjectedSandwich (event factorLaw)

theorem indices_short (p k:ℕ)(kp:k≤p){B M U b ρ κ K H:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(hp:0≤H)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b 1 κ K β→Linear μ X b ρ→price n≤β→∀(L:Fin p→FaceSpace p→L[ℝ]ℝ)(ι:Fin k↪Fin p)(e:V k)(t:ℝ),(∀j,‖L j‖≤H)→(∀i,|e i|=1)→0≤t→
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi fun _:Fin n=>μ
    |(P.real (fittedAffineSet h t X (A*A.transpose) L ι e)+P.real (fittedAffineSet h t X (A*A.transpose) L ι (-e)))/2-
     ((factorLaw A).map (fun x i=>e i*x (ι i))).real (event (fun _=>true) (fun _=>t))|≤C*β:=by
  obtain ⟨C,cp,rate⟩:=short_face p k hp Bp mp up bp r0 r1 (K:=K) κp
  refine ⟨C,cp,?_⟩
  filter_upwards [rate,eventually_ge_atTop 1] with n est n1
  intro Ω _ μ _ X r A q F β m gap pay L ι e t bound sg tn h P
  let S:CubeDensityChart.Entries p:=A*A.transpose
  let row:=fun (s:ℝ) x i=>s*e i*X x (ι i)-h*L (ι i) (marker X S x)
  have eps:=est μ X m.xm r m.rm A ι e (fun i=>L (ι i)) F sg (fun i=>bound (ι i)) m.entries
    m.fourth m.centered m.gram m.diag m.spectrum m.envelope m.positive m.second m.kurtosis gap pay
    (fun _=>true) (fun _=>t) (sum_nonneg fun _ _=>tn)
  let E:=event (k:=k) (fun _=>true) (fun _=>t)
  have em:MeasurableSet E:=by
    change MeasurableSet {x:V k|∀i,t<x i};simp only [setOf_forall];exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  have rm(s:ℝ):Measurable (row s):=by
    apply measurable_pi_lambda;intro i
    exact (measurable_const.mul ((measurable_pi_apply _).comp m.xm)).sub (measurable_const.mul ((L (ι i)).continuous.measurable.comp (marker_meas X m.xm S)))
  have pe(s:ℝ):(transformedLaw (n:=n) μ (row s)).real E=P.real (fittedAffineSet h t X (A*A.transpose) L ι (fun i=>s*e i)):=by
    unfold transformedLaw;rw [map_measureReal_apply (normalizedSum_measurable _ (rm s)) em]
    congr 1;ext x
    change (∀i,t<normalizedSum (row s) x i) ↔ ∀i,t<sumN h (fun y=>s*e i*X y (ι i)-h*L (ι i) (marker X S y)) x
    apply forall_congr';intro i;unfold normalizedSum sumN;rw [div_eq_inv_mul]
  change |((transformedLaw (n:=n) μ (row 1)).real E+(transformedLaw (n:=n) μ (row (-1))).real E)/2-_|≤_ at eps
  rw [pe,pe] at eps
  simpa only [one_mul,neg_one_mul,Pi.neg_def,E] using eps
end SelfNormalized.ShortBand
end

open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)
open ProjectedSandwich (factorLaw event)

set_option maxHeartbeats 2000000 in
/-- Given the scalar fitted-vs-affine crossing bounds for the real data-dependent thresholds, signed finite-band comparison plus finite inclusion-exclusion proves their joint cube coverage, allowing arbitrary dependence among thresholds and numerators. -/
theorem assemble_short (p:ℕ)[NeZero p]{B M U b ρ κ K H₀ D:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(hp:0≤H₀)(dp:0≤D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b 1 κ K β→Linear μ X b ρ→price n≤β→∀(t:ℝ)(L:Fin p→FaceSpace p→L[ℝ]ℝ)(G:(Fin n→Ω)→V p),
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ);let U₀:=trialNumerator (n:=n) h X
    0≤t→(∀j,‖L j‖≤H₀)→Measurable G→(∀x j,0≤G x j)→
    (∀(j:Fin p)(sg:ℝ), |sg|=1→ P.real ({x|G x j<sg*U₀ x j} ∆ fittedAffineFace h t X (A*A.transpose) L j sg)≤D*β)→
    |P.real {x|∀j,|U₀ x j|≤G x j}-EmpiricalGaussian.diagonalCdf A true t|≤C*β:=by
  classical
  have cpJ(J:Finset (Fin p)):Fintype.card J≤p:=by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (Subtype.val:J→Fin p) Subtype.val_injective
  choose C pos est using fun J:Finset (Fin p)=>indices_short p (Fintype.card J) (cpJ J) Bp mp up hp bp r0 r1 (K:=K) κp
  let H:=(p:ℝ)*D+∑J:Finset (Fin p),C J
  let N:=(∑i∈Finset.range (p+1),∑J∈(Finset.univ:Finset (Fin p)).powersetCard i,(Fintype.card (J→Bool):ℝ))
  have Hn:0≤H:=add_nonneg (mul_nonneg (Nat.cast_nonneg p) dp) (sum_nonneg (fun j _=>(pos j).le))
  have Nn:0≤N:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>Nat.cast_nonneg _))
  refine ⟨1+N*H,add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg Nn Hn),?_⟩
  filter_upwards [Filter.eventually_all.2 est,eventually_ge_atTop (1:ℕ)] with n all n1
  intro Ω _ μ _ X r A q F β model gap pay t L G h P U₀ tn lb mg gp ce
  let μ₀:=factorLaw A
  let T₀:V p→V p:=fun _ _=>t
  have b0:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans model.positive
  have posh:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega)))
  have me:=array_trial_meas (n:=n) X model.xm h t
  let nr:=fun (J:Finset (Fin p))(e:J→Bool)=>P.real (signHit U₀ G J e)
  let af:=fun (J:Finset (Fin p))(e:J→Bool)=>P.real (fittedAffineSet h t X (A*A.transpose) L (sel J) (signs J e))
  let gr:=fun (J:Finset (Fin p))(e:J→Bool)=>μ₀.real (signHit id T₀ J e)
  have nat(J:Finset (Fin p))(e:J→Bool):|nr J e-af J e|≤(p:ℝ)*D*β:=by
    change |P.real _-P.real _|≤_
    rw [signHit_reindex]
    apply (conjunction_cost P
      (fun i:Fin (Fintype.card J)=>{x|G x (sel J i)<signs J e i*U₀ x (sel J i)})
      (fun i:Fin (Fintype.card J)=>fittedAffineFace h t X (A*A.transpose) L (sel J i) (signs J e i))
      (fun i=>ce (sel J i) _ (sign_abs _))).trans
    have c:(Fintype.card J:ℝ)≤p:=by exact_mod_cast cpJ J
    rw [Fintype.card_fin];nlinarith only [mul_le_mul_of_nonneg_right c (mul_nonneg dp b0)]
  have affine(J:Finset (Fin p))(e:J→Bool):|(af J e+af J (flipSign e))/2-gr J e|≤C J*β:=by
    have a:=all J μ X r A F model gap pay L (sel J) (signs J e) t lb (fun _=>sign_abs _) tn
    have fl:signs J (flipSign e)= -(signs J e):=funext (signs_flip J e)
    dsimp only [af,gr];rw [fl,gaussian_hit_reindex];exact a
  have one(J:Finset (Fin p))(e:J→Bool):|(nr J e+nr J (flipSign e))/2-gr J e|≤H*β:=by
    have n₁:=abs_le.mp (nat J e);have n₂:=abs_le.mp (nat J (flipSign e));have g:=abs_le.mp (affine J e)
    have low: C J≤∑J:Finset (Fin p),C J:=single_le_sum (fun j _=>(pos j).le) (mem_univ J)
    have h':=(mul_le_mul_of_nonneg_right low b0)
    dsimp [H];rw [abs_le];constructor <;>linarith only [n₁.1,n₁.2,n₂.1,n₂.2,g.1,g.2,h']
  have paired(J:Finset (Fin p))(e:J→Bool):
      |(nr J e+nr J (flipSign e))/2-(gr J e+gr J (flipSign e))/2|≤H*β:=by
    have f:=one J e;have g:=one J (flipSign e);rw [flip_twice] at g
    exact paired_abs_transfer _ _ _ _ _ _ f g (by simp)
  have main:=fitted_cube_synthesis P μ₀ U₀ G id T₀ me.1 mg measurable_id measurable_const
    gp (fun _ _=>tn) (mul_nonneg Hn b0) paired
  rw [←cube_gaussian_level];apply main.trans
  change N*(H*β)≤(1+N*H)*β
  linarith only [b0]

end SelfNormalized.ShortBand
end
end

/-! ## Joint control of the observed statistic and its fitted faces -/

section
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion
open PolynomialBandShift (Frame)

private theorem split_measure {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](m l:ℕ)(D:Set (Fin (m+l)→Ω)):
    (Measure.pi (fun _:Fin (m+l)=>μ)).real D =
    ((Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin l=>μ))).real ((OrdinaryCLT.glue m l) ⁻¹' D):=by
  rw [←(OrdinaryCLT.glue_preserves μ m l).map_eq]
  simp only [Measure.real,MeasurableEquiv.map_apply]

/-- Replace the observed face by its quadratic affine approximation on the full
sample. The supplied exceptional set is charged once, regardless of its
dependence on the test statistic and its critical value. -/
theorem short_crossing (p:ℕ){v κ K η B₀ B M U b ρ D:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D)(mp:0≤M)(up:0≤U)(j:Fin (p+1)):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V (p+1))(r:Ω→ℝ)(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){q:ℕ}(F:Frame (p+1) q 2){β a:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b 1 κ K β→Linear μ X b ρ→price n≤β→
    let s:Model (p+1):=(fun i j=>A i j,fun i j=>(A*A.transpose) i j,a)
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    s∈scatterClass (p+1) v κ K η B₀→∀(G:(Fin n→Ω)→V (p+1))(Z:Set (Fin n→Ω)),P.real Z≤D*β→
    (∀x,x∉Z→|G x j-fittedGaussianFace j (fullScatter h X x,fullMean h X x,a)|≤D*fourthWidth h r x)→
    ∀sg:ℝ,|sg|=1→ P.real ({x|G x j<sg*trialNumerator h X x j} ∆
      fittedAffineFace h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg)≤C*β:=by
  classical
  obtain ⟨δ,J,C,δp,J0,cp,phys⟩:=fitted_crossing_short p (B:=B₀) (b:=b) vp kp Kp ep bp (show 0≤midpoint ρ by unfold midpoint;linarith) (show midpoint ρ<1 by unfold midpoint;linarith) j
  obtain ⟨_,H,_,H0,diff⟩:=fitted_gaussian_face_taylor p (B:=B₀) vp kp Kp ep j
  let V₀:=(numMarks (p+1):ℝ)*(1+U)^2
  have V0:0≤V₀:=by dsimp [V₀];positivity
  let ε:=fraction 1 H M U ρ
  have pe:0<ε:=fraction_pos 1 H0 up mp r1
  let W:=8+ε⁻¹
  have wp:0<W:=by unfold W;positivity
  refine ⟨1+D+4*V₀/δ^2+2*C*(2*J*V₀+3*D+2*W),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*b/ε)^2)] with n n2 nH
  intro Ω _ μ _ X r A q F β a model lin pay s h P hs G Z Zb cap sg sgu
  obtain ⟨m,l,mn,m0,l0,nh,ms,ls,nib⟩:
      ∃m l:ℕ,m+l=n ∧ 0<m ∧ 0<l ∧ h^2*((m:ℝ)+l)=1 ∧
        1/2≤h*sqrt (m:ℝ) ∧ 1/2≤h*sqrt (l:ℝ) ∧ (m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*(n:ℝ)⁻¹:=
    ⟨n/2,n-n/2,within_half n2⟩
  subst n
  let N:=m+l
  have npos:0<(N:ℝ):=by exact_mod_cast (show 0<N by dsimp [N];omega)
  have np:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by dsimp [N];omega)
  have nR:(m:ℝ)+l=(N:ℝ):=by simp [N]
  have hsq:h^2=(N:ℝ)⁻¹:=by dsimp only [h,N];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  let L:=faceGrad s j
  have lu:‖L‖≤H:=(diff s hs).1
  let R:=ε*sqrt (N:ℝ)
  let ι:Fin 1↪Fin (p+1):=⟨fun _=>j,fun _ _ _=>Subsingleton.elim ..⟩
  have gap(t:ℝ)(lo:b≤|t|)(hi:|t|≤R):
      ‖Cramer.phi μ (fun y=>t*(sg*X y j-h*L (marker X (A*A.transpose) y)))‖≤midpoint ρ:=by
    let u:V 1:=fun _=>t
    have uv:‖u‖=|t|:=by simp [u,pi_norm_const,Real.norm_eq_abs]
    have z:=short_gap μ X model.xm r model.rm (A*A.transpose) ι (fun _=>sg) (fun _=>L) H0 mp up r1
      (show 0<N by dsimp [N];omega) (fun _=>sgu) (fun _=>lu) model.entries model.envelope model.second lin u
      (lo.trans_eq uv.symm) (uv.le.trans hi)
    unfold linLoad at z
    simpa only [Fin.sum_univ_one,u,ι,Function.Embedding.coeFn_mk,h,N] using z
  have bR:2*b≤R:=by unfold R;rw [mul_comm ε,←div_le_iff₀ pe];exact le_sqrt_of_sq_le nH
  let w0:=W*β
  have bn:0≤β:=(inv_nonneg.mpr npos.le).trans model.positive
  have hi8:8*(N:ℝ)⁻¹≤w0:=mul_le_mul (le_add_of_nonneg_right (inv_nonneg.mpr pe.le)) model.positive (by positivity) wp.le
  have less(k:ℕ)(k0:0<k)(hk:k≤N)(size:1/2≤h*sqrt (k:ℝ))
      (ki:(k:ℝ)⁻¹≤8*(N:ℝ)⁻¹):Adequate k R w0:=by
    refine ⟨ki.trans hi8,?_⟩
    have lp:=log_nonneg np
    have c1:ε⁻¹*price N≤w0:=mul_le_mul (le_add_of_nonneg_left (by norm_num)) pay (by unfold price; positivity) wp.le
    have root:=sqrt_pos.mpr npos
    change 1/2≤(sqrt (N:ℝ))⁻¹*sqrt (k:ℝ) at size
    rw [←div_eq_inv_mul,le_div_iff₀ root] at size
    have d: (N:ℝ)/2 ≤ sqrt (N:ℝ)*sqrt (k:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left size root.le,sq_sqrt npos.le]
    have l:=log_le_log (show 0<(k:ℝ) by exact_mod_cast k0) (show (k:ℝ)≤N by exact_mod_cast hk)
    have dv:=mul_le_mul c1 (mul_le_mul_of_nonneg_left d pe.le) (by positivity) (show 0≤w0 from mul_nonneg wp.le bn)
    rw [show ε⁻¹*price N*(ε*((N:ℝ)/2))=(1+log N)/2 by unfold price;field_simp] at dv
    dsimp [R]; nlinarith only [dv,l,lp,sq_nonneg (log (N:ℝ))]
  let e:=OrdinaryCLT.glue (X:=Ω) m l
  let P₁:=Measure.pi (fun _:Fin m=>μ)
  let P₂:=Measure.pi (fun _:Fin l=>μ)
  let gt:=fun w:(Fin m→Ω)×(Fin l→Ω)=>fittedGaussianFace j (rawScatter h X w.1 w.2,rawMean h X w.1 w.2,a)
  let cut:=fun w=>if e w∈Z then gt w else G (e w) j
  let w₁:=fun x:Fin m→Ω=>D*fourthWidth h r x
  let w₂:=fun x:Fin l→Ω=>D*fourthWidth h r x
  have intR:=model_integrable_fourth μ X r A F model
  obtain ⟨am,ap,ai,ae⟩:=fourthWidth_formula μ m h r model.rm intR
  obtain ⟨bm,bp₁,bi,be⟩:=fourthWidth_formula μ l h r model.rm intR
  have sgp(w):fullScatter h X (e w)=rawScatter h X w.1 w.2:=by
    funext i k;unfold fullScatter rawScatter;rw [OrdinaryCLT.sum_glue w (fun y=>X y i*X y k)]
  have mnp(w):fullMean h X (e w)=rawMean h X w.1 w.2:=by
    funext i;unfold fullMean rawMean;rw [OrdinaryCLT.sum_glue w (fun y=>X y i)]
  have cb(x:Fin m→Ω)(y:Fin l→Ω):
      |cut (x,y)-gt (x,y)|≤w₁ x+w₂ y:=by
    by_cases ez:e (x,y)∈Z
    · simp only [cut,if_pos ez,sub_self,abs_zero];exact add_nonneg (mul_nonneg dp (ap _)) (mul_nonneg dp (bp₁ _))
    · have g:=cap _ ez;rw [sgp,mnp] at g
      simp only [cut,if_neg ez]
      exact g.trans ((mul_le_mul_of_nonneg_left (fourthWidth_glue h r (x,y)) dp).trans_eq (mul_add ..))
  have w:=phys s hs μ X model.xm model.fourth model.centered model.gram m0 l0 h R w0 sg true
    nh ms ls bR (less m m0 (by dsimp [N];omega) ms ((le_add_of_nonneg_right (by positivity)).trans nib))
      (less l l0 (by dsimp [N];omega) ls ((le_add_of_nonneg_left (by positivity)).trans nib)) gap cut w₁ w₂
    (am.const_mul _) (bm.const_mul _) (ai.const_mul _) (bi.const_mul _)
    (fun x=>mul_nonneg dp (ap x)) (fun y=>mul_nonneg dp (bp₁ y)) (fun x y _=>cb x y)
  let f:=fun y=>sg*X y j-h*L (marker X (A*A.transpose) y)
  let e₁:={x:Fin (m+l)→Ω|G x j<sg*trialNumerator h X x j}
  let e₂:=fittedAffineFace (n:=m+l) h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg
  let f₁:={z:(Fin m→Ω)×(Fin l→Ω)|cut z<h*(∑i,sg*X (z.1 i) j)+h*(∑i,sg*X (z.2 i) j)}
  let f₂:={z:(Fin m→Ω)×(Fin l→Ω)|factorRadius A a<h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))}
  have inx:e ⁻¹' (e₁∆e₂) ⊆ e ⁻¹' Z ∪ (f₁∆f₂):=by
    intro z hz;by_cases zz:e z∈Z
    · exact Or.inl zz
    right
    have qa:(e z∈e₁)↔z∈f₁:=by
      change (G (e z) j<sg*(h*∑i,X (e z i) j))↔cut z<_
      simp only [cut,if_neg zz,←Finset.mul_sum]
      rw [OrdinaryCLT.sum_glue z (fun y=>X y j)]
      rw [show sg*(h*((∑i,X (z.1 i) j)+(∑i,X (z.2 i) j)))=
        h*(sg*∑i,X (z.1 i) j)+h*(sg*∑i,X (z.2 i) j) by ring]
    have qb:(e z∈e₂)↔z∈f₂:=by
      change (factorRadius A a<h*∑i,f (e z i))↔_
      rw [OrdinaryCLT.sum_glue z f,mul_add];rfl
    change (e z∈e₁ ∧ e z∉e₂) ∨ (e z∈e₂ ∧ e z∉e₁) at hz
    change (z∈f₁ ∧ z∉f₂) ∨ (z∈f₂ ∧ z∉f₁)
    rwa [←qa,←qb]
  let V:=h^4*((m:ℝ)+l)*∑i,∫x,(markRows X (A*A.transpose) x i)^2 ∂μ
  have wij: (P₁.prod P₂).real (f₁∆f₂)≤
      4*V/δ^2+2*C*(2*J*V+(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)+w0+w0):=by
    simpa only [WildFourier.face,if_true,show s.2.1 j j=1 from model.diag j,sqrt_one,one_mul] using w
  have vb:V≤V₀*β:=by dsimp only [V];rw [nR];exact model_mark_variance μ X r A F model
  have intb:(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)≤3*D*β:=by
    dsimp only [w₁,w₂,P₁,P₂];rw [integral_const_mul,integral_const_mul,ae,be]
    have kd:=model.kurtosis
    change (N:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β at kd
    have mb:(m:ℝ)*(∫x,(h*r x)^4 ∂μ)+(l:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β:=by rw [←add_mul,nR];exact kd
    nlinarith only [mul_le_mul_of_nonneg_left mb dp,mul_le_mul_of_nonneg_left (hsq.le.trans model.positive) dp]
  change P.real (e₁∆e₂)≤_
  rw [split_measure μ m l (e₁∆e₂)]
  apply (measureReal_mono inx).trans ((measureReal_union_le ..).trans _)
  change (P₁.prod P₂).real (e ⁻¹' Z)+(P₁.prod P₂).real (f₁∆f₂)≤_
  have zb:(P₁.prod P₂).real (e ⁻¹' Z)≤D*β:=(split_measure μ m l Z).ge.trans Zb
  apply (add_le_add zb wij).trans
  have β0:0≤β:=(inv_nonneg.mpr npos.le).trans model.positive
  have dv:4*V/δ^2≤4*(V₀*β)/δ^2:=div_le_div_of_nonneg_right (by linarith only [vb]) (sq_nonneg _)
  have inb:2*J*V+(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)+w0+w0≤ (2*J*V₀+3*D+2*W)*β:=by
    dsimp only [w0]
    nlinarith only [mul_le_mul_of_nonneg_left vb (by positivity:0≤2*J),intb]
  have cx:=mul_le_mul_of_nonneg_left inb (by positivity:0≤2*C)
  calc _ ≤ D*β+(4*(V₀*β)/δ^2+2*C*((2*J*V₀+3*D+2*W)*β)):=add_le_add le_rfl (add_le_add dv cx)
       _ ≤ _ := by rw [div_eq_mul_inv,div_eq_mul_inv];nlinarith only [β0]
end SelfNormalized.ShortBand
end
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion
open PolynomialBandShift (Frame)

/-- A same-sample Gaussian scatter approximation to all the fitted cut
faces, outside a single exceptional event of order β, is enough for the
two-sided actual coverage bound of order β. -/
theorem short_coverage (p:ℕ){κ K η B M U b ρ D:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V (p+1))(r:Ω→ℝ)(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){q:ℕ}(F:Frame (p+1) q 2){β a:ℝ},
    a∈Icc η (1-η)→RawTrialModel (n:=n) μ X r A F B M U b 1 κ K β→Linear μ X b ρ→price n≤β→
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    ∀(G:(Fin n→Ω)→V (p+1))(Z:Set (Fin n→Ω)),Measurable G→(∀x j,0≤G x j)→P.real Z≤D*β→
    (∀x,x∉Z→∀j,|G x j-fittedGaussianFace j (fullScatter h X x,fullMean h X x,a)|≤D*fourthWidth h r x)→
    |P.real {x|∀j,|trialNumerator h X x j|≤G x j}-a|≤C*β:=by
  choose C pos cross using fun j:Fin (p+1)=>short_crossing p (B₀:=max 1 U) (B:=B) (M:=M) (U:=U)
      zero_lt_one kp Kp ep bp r0 r1 dp mp up j
  choose δ H _ Hpos jet using fun j:Fin (p+1)=>fitted_gaussian_face_taylor p (B:=max 1 U) zero_lt_one kp Kp ep j
  let D₁:=∑j,C j
  let H₁:=∑j,H j
  have DD:0≤D₁:=sum_nonneg (fun j _=>(pos j).le)
  have HH:0≤H₁:=sum_nonneg (fun j _=>Hpos j)
  obtain ⟨V,vp,fe⟩:=assemble_short (p+1) (K:=K) Bp mp up HH DD bp r0 r1 kp
  refine ⟨V,vp,?_⟩
  filter_upwards [Filter.eventually_all.2 cross,fe] with n ce fe
  intro Ω _ μ _ X r A q F β a ac model lin pay h P G Z gm gn zb ok
  let s:Model (p+1):=(fun i j=>A i j,fun i j=>(A*A.transpose) i j,a)
  have hs:=model_scatter_compact μ X r A F ep ac model
  have gr(j:Fin (p+1)):‖faceGrad s j‖≤H₁:=
    ((jet j s hs).1).trans (single_le_sum (fun j _=>Hpos j) (mem_univ j))
  have w(j:Fin (p+1))(sg:ℝ)(su:|sg|=1):P.real ({x|G x j<sg*trialNumerator h X x j} ∆
      fittedAffineFace h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg)≤D₁*β:=by
    have z:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans model.positive
    exact (ce j μ X r A F model lin pay hs G Z zb (fun x nx=>ok x nx j) sg su).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _=>(pos j).le) (mem_univ j)) z)
  have qr:=gaussian_cube_level A model.diag ep (ep.trans_le ac.1) ac.2
  have rad:=fe μ X r A F model lin pay (factorRadius A a) (faceGrad s) G qr.2.1 gr gm gn w
  rwa [←radius_is_diagonal,qr.2.2.2] at rad
end SelfNormalized.ShortBand
end
end

/-! ## The projected gap on the linear coordinates -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification EmpiricalEndpoint
open scoped Classical
variable {p m:ℕ} {b ρ:ℝ}
def unitIndex (j:Fin p):Fin p→Fin (1+1):=fun i=>if i=j then 1 else 0

theorem unit_inj : Function.Injective (unitIndex (p:=p)):=by
  intro i j h
  by_contra ne
  have q:=congrFun h i
  simp [unitIndex,ne] at q

theorem indices (p:ℕ):liftIndices p 1=Finset.univ.image unitIndex:=by
  ext e
  simp only [liftIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨j,jp⟩:∃j:Fin p,e j≠0:=by
      by_contra! h
      simp [h] at l
    have je:(e j:ℕ)=1:=by have q:=Fin.isLt (e j);have t:=Fin.val_ne_zero_iff.mpr jp;omega
    refine ⟨j,?_⟩
    funext i
    unfold unitIndex
    split
    · subst i; exact Fin.ext je.symm
    · rename_i ne
      have q:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j}:Finset (Fin p)))
        (f:=fun k=>(e k:ℕ)) (fun _ _ _=>Nat.zero_le _)
      rw [Finset.sum_pair ne] at q
      apply Fin.ext
      change 0=(e i:ℕ)
      change (e i:ℕ)+(e j:ℕ)≤∑k,(e k:ℕ) at q
      omega
  · rintro ⟨j,rfl⟩
    simp [unitIndex,apply_ite Fin.val]
theorem monomial (x:Vec p) (j:Fin p):
    (∏i,(x i)^(unitIndex j i:ℕ))=x j:=by
  rw [Finset.prod_eq_single j]
  · simp [unitIndex]
  · intro i _ ne; simp [unitIndex,ne]
  · simp

theorem projected_one [NeZero p] (P:RowLaw p) (le:p≤m) (h:projectedGap P m b ρ):
    liftGap P 1 b ρ:=by
  intro t high
  rw [indices,Finset.sum_image unit_inj.injOn] at high
  simp_rw [indices,Finset.sum_image unit_inj.injOn,monomial]
  have g:=h univ univ_nonempty (by simpa using le) (fun i=>t (unitIndex i)) 0 (by simpa using high)
  simpa using g

theorem trivial_lift (P:RowLaw p) (d:ℕ) (b:ℝ) : liftGap P d b 1:=by
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  intro t _
  apply (norm_integral_le_integral_norm _).trans
  simp only [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  simp

theorem full_gap (P:RowLaw p) (g:liftGap P 1 b ρ) (u:Vec p) (hi:b^2≤∑i,u i^2):
    ‖∫x, Complex.exp (Complex.I*((∑i,u i*x i):ℝ)) ∂(P:Measure (Vec p))‖≤ρ:=by
  let t:(Fin p→Fin (1+1))→ℝ:=Function.extend unitIndex u 0
  have e(i:Fin p):t (unitIndex i)=u i:=unit_inj.extend_apply _ _ _
  have w:=g t (by rw [indices,Finset.sum_image unit_inj.injOn];simpa only [e] using hi)
  simpa only [indices,Finset.sum_image unit_inj.injOn,monomial,e] using w

theorem capped_linear (P:RowLaw p) (g:liftGap P 1 b ρ) (bp:0<b)
    (d:ℝ) (cap:∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤d):
    Linear (P:Measure (Vec p)) (capRow d) b ρ:=by
  intro k ι e z su hi
  let u:Vec p:=Function.extend ι (fun i=>z i*e i) 0
  have ue(i:Fin k):u (ι i)=z i*e i:=ι.injective.extend_apply _ _ _
  have rep(f:Fin p→ℝ)(zero:∀i,u i=0→f i=0):∑i,f i=∑j,f (ι j):=by
    rw [←Finset.sum_image ι.injective.injOn]
    apply (Finset.sum_subset (Finset.subset_univ _) _).symm
    intro i _ h
    apply zero
    have h0:¬∃j,ι j=i:=by simpa using h
    simp [u,Function.extend,h0]
  have hl:b^2≤∑i,u i^2:=by
    rw [rep _ (by simp +contextual)]
    have q:‖z‖≤sqrt (∑i,u (ι i)^2):=by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr ?_
      intro i
      have h:=(Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>u (ι j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))
      apply le_sqrt_of_sq_le
      rw [Real.norm_eq_abs]
      have eq:|u (ι i)|=|z i|:=by rw [ue,abs_mul,su,mul_one]
      rwa [←eq,sq_abs]
    exact (sq_le_sq₀ bp.le (sqrt_nonneg _)).mpr (hi.trans q) |>.trans_eq (sq_sqrt (by positivity))
  apply le_trans _ (full_gap P g u hl)
  apply le_of_eq
  unfold Cramer.phi
  congr 1
  apply integral_congr_ae
  filter_upwards [cap] with x hx
  rw [rep (fun i=>u i*x i) (by simp +contextual),mul_comm Complex.I]
  simp only [linLoad,capRow,if_pos hx,ue,mul_assoc]
end SelfNormalized.ShortBand
end
end

/-! ## The bounded parent and the fourth-moment transfer -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open WildEndpoint WildCube EmpiricalEndpoint
open scoped Matrix
theorem div_price {n:ℕ}[NeZero n]{C:ℝ}(c:0≤C):C/(n:ℝ)≤C*price n:=by
  unfold price;rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have lp:=log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)
  apply le_mul_of_one_le_right c
  nlinarith
section
open EmpiricalCube
open Experiments Specification EmpiricalGaussian EmpiricalRankEvents
open EmpiricalMoments CubeDensityChart EmpiricalTwoBands EmpiricalReservoir OrdinaryCLT
open PolynomialBandShift (Frame frame_exists)


variable (ν : ProbabilityMeasure ℝ)
set_option maxHeartbeats 1800000 in
theorem bounded_linear {B:ℝ} (weights:matching ν B) (p:ℕ){η M κ K b ρ D:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw (p+1)),standardRows Q→momentBound Q 4 M→spectralBounds Q κ K→
      liftGap Q 1 b ρ→(∀ᵐx ∂(Q:Measure (Vec (p+1))),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤C*price n:=by
  classical
  obtain ⟨q,⟨F⟩⟩:=frame_exists (p+1) 2
  let T:=sqrt (((p+1:ℕ):ℝ)/(η/2))
  obtain ⟨E,Ep,fit⟩ := fit_four_regular (p:=p+1) (Λ:=K) mp kp
  obtain ⟨H,Hp,cdf⟩ := WildCube.Product.conditional_cube (p+1) weights (half_pos kp)
    (K+κ/2) (show 0≤T from sqrt_nonneg _)
  obtain ⟨J,Jp,cut⟩:=conditional_cube_cdf_cutoff ν p ep el (half_pos kp) (add_pos Kp (half_pos kp))
  let ZC:=E+8*H*625/η
  let wC:=J*H*625
  let C₀:=ZC+wC
  have Z0:0≤ZC:=by dsimp only [ZC];positivity
  have w0:0≤wC:=by dsimp only [wC];positivity
  have c0:0≤C₀:=add_nonneg Z0 w0
  obtain ⟨V,Vp,physical⟩:=short_coverage p kp Kp ep (by positivity:(0:ℝ)≤1+D)
    (by positivity:(0:ℝ)≤2+2*((p+1:ℕ):ℝ)) zero_le_one bp r0 r1 c0
  obtain ⟨N,large⟩:=eventually_atTop.1 physical
  let C:=1+(N:ℝ)+V*(8*(1+((p+1:ℕ):ℝ)*M)+1)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst Q std mom spec gap cap a ac
  let μ:Measure (Vec (p+1)):=Q
  let P:=Measure.pi (fun _:Fin n=>μ)
  letI:IsProbabilityMeasure μ:=Q.2
  letI:IsProbabilityMeasure P:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ap:0<a:=ep.trans_le ac.1
  have a1:a<1:=by linarith only [ep,ac.2]
  by_cases nN:N≤n
  swap
  · have ev:0≤coverage Q (wildSingle (n:=n) ν .absolute) a ∧ coverage Q (wildSingle (n:=n) ν .absolute) a≤1:=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    have one:|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    apply one.trans;apply le_trans _ (div_price (n:=n) (show 0≤C by unfold C;positivity));rw [le_div_iff₀ np,one_mul]
    have lt:(n:ℝ)≤N:=by exact_mod_cast le_of_lt (lt_of_not_ge nN)
    have w:0≤V*(8*(1+((p+1:ℕ):ℝ)*M)+1):=by positivity
    dsimp only [C];linarith
  let h:=(sqrt (n:ℝ))⁻¹;have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hsq:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  let X:=capRow (p:=p+1) (D*sqrt n);let r:=fun x=>1+‖X x‖
  let data:=fun z:Rows n (p+1)=>fun i=>X (z i)
  obtain ⟨A,β,_,_,βb,_,model⟩:=true_quartic_model Q dp.le kp bp.le F std mom spec (trivial_lift Q 2 b) cap
  change RawTrialModel (n:=n) μ X r A F (1+D) (2+2*((p+1:ℕ):ℝ)) 1 b 1 κ K β at model
  obtain ⟨Z,zb,good⟩:=fit n Q std mom spec
  let B₁:={z:Rows n (p+1)|η/4≤H*625*fourthWidth h r z}
  let bad:=data ⁻¹' Z ∪ B₁
  have ae:data=ᵐ[P]id:=canonical_array_ae Q D cap
  have pb:P.real (data ⁻¹' Z)=P.real Z:=by
    apply measureReal_congr;filter_upwards [ae] with z az;change (data z∈Z)=(z∈Z);rw [az];rfl
  have β0:0≤β:=(inv_nonneg.mpr np.le).trans model.positive
  have bB:P.real bad≤C₀*β:=by
    have orig:P.real (data ⁻¹' Z)≤E*β:=by
      rw [pb];exact zb.trans (by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left model.positive Ep.le)
    have price:P.real B₁≤(8*H*625/η)*β:=model_large_price μ X r A F Hp ep model
    apply (measureReal_union_le ..).trans ((add_le_add orig price).trans _)
    change E*β+(8*H*625/η)*β≤((E+8*H*625/η)+wC)*β
    nlinarith only [mul_nonneg w0 β0]
  let G:=fun z:Rows n (p+1)=>fun j=>cutoff (wild ν) .absolute (data z) a*sqrt (sampleRawGram (data z) j j)
  have Gm:Measurable G:=measured_data_faces ν X model.xm ap a1
  have Gp(z:Rows n (p+1))(j):0≤G z j:=mul_nonneg (cutoff_pos ν _ ap) (sqrt_nonneg _)
  have raw(z:Rows n (p+1)):fullScatter h X z=sampleRawGram (data z):=by
    funext i j;change h^2*_=(n:ℝ)⁻¹*_;rw [hsq]
  have mean(z:Rows n (p+1)):fullMean h X z=fittedMean (data z):=by
    funext j;unfold fullMean fittedMean;rw [hsq];simp [data,Finset.sum_apply,smul_eq_mul]
  have err(z:Rows n (p+1))(ez:z∉bad)(j:Fin (p+1)):
      |G z j-fittedGaussianFace j (fullScatter h X z,fullMean h X z,a)|≤C₀*fourthWidth h r z:=by
    have w:=good (data z) (fun hz=>ez (Or.inl hz))
    have lower:H*cubePrice (data z)≤H*625*fourthWidth h r z:=by
      rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ Hp.le
      exact full_price_bound X r (fun z=>(model.envelope z).2.2) z
    have small:H*cubePrice (data z)≤η/4:=lower.trans (le_of_lt (lt_of_not_ge (fun hz=>ez (Or.inr hz))))
    have pp:0<cubePrice (data z):=by unfold cubePrice;positivity
    have design := WildCube.Product.normDesign (data z) (half_pos kp) w.1
      (fun i=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (w.2.1 i)) w.2.2.1 w.2.2.2.1
    have est := cdf _ _ pp design
    simp_rw [WildCube.Product.normConditional _ ν _ w.2.2.1] at est
    have g:=cut (data z) w.2.1 (fun j=>(w.2.2.1 j).1) w.1 w.2.2.2.1 (mul_pos Hp pp) small est a ac j
    rw [raw,mean];apply g.trans
    have W0:0≤fourthWidth h r z:=by unfold fourthWidth;positivity
    have z₁:=mul_le_mul_of_nonneg_left lower Jp.le
    change J*(H*cubePrice (data z))≤(ZC+J*H*625)*fourthWidth h r z
    nlinarith only [z₁,mul_nonneg Z0 W0]
  have linear:Linear μ X b ρ:=capped_linear Q gap bp _ cap
  have pr:0≤price n:=div_nonneg (by linarith [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]) np.le
  have model₁:RawTrialModel (n:=n) μ X r A F (1+D) (2+2*((p+1:ℕ):ℝ)) 1 b 1 κ K (β+price n):=
    {model with positive:=model.positive.trans (le_add_of_nonneg_right pr), kurtosis:=model.kurtosis.trans (le_add_of_nonneg_right pr)}
  have rawres:=large n nN μ X r A F ac model₁ linear (le_add_of_nonneg_left β0) G bad Gm Gp
    (bB.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pr) c0)) err
  have eqv(z:Rows n (p+1)):
      (∀j,|trialNumerator h X z j|≤G z j)↔wildSingle ν .absolute (data z) a:=by
    change _↔maximum .absolute (data z)≤cutoff (wild ν) .absolute (data z) a
    rw [absolute_event_raw X hp (cutoff_pos ν _ ap) z]
    apply forall_congr';intro j
    change _≤_*sqrt ((n:ℝ)⁻¹*∑i,X (z i) j*X (z i) j)↔_≤_*sqrt (h^2*∑i,(X (z i) j)^2)
    simp only [hsq,pow_two]
  have law:P.real {z|∀j,|trialNumerator h X z j|≤G z j}=coverage Q (wildSingle (n:=n) ν .absolute) a:=by
    apply measureReal_congr
    filter_upwards [ae] with z az
    change (∀j,|trialNumerator h X z j|≤G z j)=(wildSingle ν .absolute z a)
    apply propext;simpa only [az,id_eq] using eqv z
  rw [law] at rawres
  have q:=βb.trans (div_price (n:=n) (by positivity))
  apply rawres.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add q (le_refl (price n))) Vp.le).trans
  dsimp only [C]; nlinarith only [pr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) pr]

end
open Experiments Specification EmpiricalRankEvents EmpiricalEndpoint WildCube
variable {ν : ProbabilityMeasure ℝ}

/-- Fixed-dimensional ordinary single wild coverage for absolute maxima.
Only the linear Cramér condition is used. -/
theorem fixed_linear (p:ℕ) [NeZero p] {B η M κ K b ρ:ℝ} (weights:matching ν B)
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1) :
    ∃ C:ℝ, 0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),
      standardRows P → momentBound P 4 M → spectralBounds P κ K → liftGap P 1 b ρ →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*price n := by
  have bounded (D U k L c r:ℝ) (dp:0<D) (Up:0≤U) (sp:0<k) (Lp:0<L)
      (cp:0<c) (r0:0≤r) (rl:r<1) :
      ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw p),standardRows Q→momentBound Q 4 U→spectralBounds Q k L→
      liftGap Q 1 c r→(∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (wildSingle (n:=n) ν .absolute) a-a|≤C*price n := by
    cases p with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m => exact bounded_linear ν weights m ep eh Up sp Lp cp r0 rl dp
  obtain ⟨N,D,U,k,L,c,r,dp,Up,sp,Lp,cp,rr,parents⟩:=quartic_parent_transfer ν p 1 mp kp Kp bp r1
  have r0:0≤max 0 r:=le_max_left ..
  have rl:max 0 r<1:=max_lt zero_lt_one rr
  obtain ⟨H,Hp,R⟩:=bounded D U k L c (max 0 r) dp Up sp Lp cp r0 rl
  let C:=1+(N:ℝ)+H+2*(1+(p:ℝ)*M)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst P std mom spec gap
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have n1:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  unfold uniformError;apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    by_cases large:N≤n
    · obtain ⟨Q,sQ,mQ,cQ,gQ,cap,coverageDiff⟩:=parents n large P std mom spec gap
      have g:liftGap Q 1 c (max 0 r):=fun t ht=>(gQ t ht).trans (le_max_right ..)
      have z:=R n Q sQ mQ cQ g cap a ha
      have d:=coverageDiff ep eh ha
      have tr:=abs_add_le (coverage P (wildSingle (n:=n) ν .absolute) a-coverage Q (wildSingle (n:=n) ν .absolute) a) (coverage Q (wildSingle (n:=n) ν .absolute) a-a)
      rw [sub_add_sub_cancel] at tr
      apply (tr.trans (add_le_add (d.trans (div_price (n:=n) (by positivity))) z)).trans
      rw [←add_mul];apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]) n1.le);dsimp only [C];linarith only [Nat.cast_nonneg (α:=ℝ) N]
    · have av:0≤a ∧ a≤1:=⟨ep.le.trans ha.1,by linarith [ha.2]⟩
      have ev:0≤coverage P (wildSingle (n:=n) ν .absolute) a ∧ coverage P (wildSingle (n:=n) ν .absolute) a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
      have one:|coverage P (wildSingle (n:=n) ν .absolute) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
      apply one.trans
      apply le_trans _ (div_price (n:=n) (show 0≤C by unfold C;positivity))
      rw [le_div_iff₀ n1,one_mul]
      have nn:(n:ℝ)≤N:=by exact_mod_cast (le_of_lt (lt_of_not_ge large))
      dsimp only [C];nlinarith only [nn,Hp.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) mp]
end SelfNormalized.ShortBand
end
end

/-! ## Fixed dimension and a growing range under the original data class -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem price_nonneg (n:ℕ) [NeZero n] : 0≤price n:=by
  have q:=log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)
  unfold price;positivity

theorem price_control (n p:ℕ) [NeZero n] [NeZero p]:
    (1+log n)*price n≤bandRemainder n p:=by
  have a:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have d:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have v:=log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (Nat.cast_nonneg n) d)
  unfold price bandRemainder bandLog
  rw [←mul_div_assoc,←pow_two]
  have s:=log_nonneg a
  gcongr

/-- Fixed dimension, uniform in laws and sample sizes. The projected gap
is used with zero coefficients on the squares. For the finitely many n
where projections need not include all p coordinates, use the unit bound. -/
theorem fixed_data (h:Parameters ν B η β M κ K b ρ) (p:ℕ) :
    ∃C:ℝ, 0<C ∧ ∀ [NeZero p] (n:ℕ) [NeZero n] (P:RowLaw p), Data 1 M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*price n := by
  by_cases hp:p=0
  · exact ⟨1,zero_lt_one,by intro v;exact False.elim (NeZero.ne p hp)⟩
  letI : NeZero p := ⟨hp⟩
  obtain ⟨D,dp,gen⟩:=fixed_linear p h.weights h.eta_pos h.eta_lt.le h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_hi
  refine ⟨max D (exp p),lt_max_of_lt_left dp,?_⟩
  intro inst n ns P data
  by_cases small:p≤⌈(1:ℝ)*(1+log n)⌉₊
  · exact (gen n P data.std data.fourth data.spectrum (projected_one P small data.gap)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (price_nonneg n))
  have hn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have L:1*(1+log n)<(p:ℝ):=(Nat.le_ceil _).trans_lt (by exact_mod_cast lt_of_not_ge small)
  have pn:(n:ℝ)≤exp p:=(log_le_iff_le_exp hn).mp (by linarith)
  have u:1≤max D (exp p)*price n:=by
    apply le_trans _ (div_price (n:=n) (le_trans dp.le (le_max_left ..)))
    rw [le_div_iff₀ hn,one_mul];exact pn.trans (le_max_right ..)
  refine le_trans ?_ u
  apply (uniform_iff h.eta_pos h.eta_lt P).mpr
  intro a ha
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have ev:0≤coverage P (wildSingle (n:=n) ν .absolute) a ∧ coverage P (wildSingle (n:=n) ν .absolute) a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
  unfold signedError
  exact abs_le.2 ⟨by linarith [h.eta_pos,ha.2],by linarith [h.eta_pos,ha.1]⟩

/-- A diagonal consequence for increasing dimension. The cutoff is existential.
No polynomial or exponential growth rate is asserted for this cutoff. -/
theorem growing_data (h:Parameters ν B η β M κ K b ρ) :
    ∃d:ℕ→ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀(n p:ℕ)[NeZero n][NeZero p],p≤d n→∀P:RowLaw p,
      Data 1 M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ bandRemainder n p := by
  classical
  choose C pos bound using fixed_data h
  let U:=fun n:ℕ => 1+log (max (n:ℝ) 1)
  have inc:Monotone U:=by
    intro i j le
    exact add_le_add le_rfl (log_le_log (show 0<max (i:ℝ) 1 by positivity)
      (max_le_max (show (i:ℝ)≤j by exact_mod_cast le) le_rfl))
  have grow:Tendsto U atTop atTop:=by
    apply tendsto_atTop.2;intro x
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (exp x)]
      with i hi
    have v := log_le_log (exp_pos x) (hi.trans (le_max_left (i:ℝ) 1))
    rw [log_exp] at v
    unfold U;linarith
  let valid := fun n m:ℕ => ∀i:ℕ,i≤m→C i ≤ U n
  let d:=fun n:ℕ=>Nat.findGreatest (valid n) n
  have mono:Monotone d:=by
    intro i j le
    exact Nat.findGreatest_mono (P:=valid i) (Q:=valid j)
      (fun _ good m ml=>(good m ml).trans (inc le)) le
  refine ⟨d,mono,?_,?_⟩
  · apply tendsto_atTop.2;intro m
    have ev : ∀ᶠ n in atTop,valid n m := by
      have all := Filter.eventually_all.mpr
        (fun i:Fin (m+1)=>grow.eventually_ge_atTop (C i.val))
      filter_upwards [all] with n hv
      exact fun i il=>hv ⟨i,by omega⟩
    filter_upwards [ev,eventually_ge_atTop m] with n good le
    exact Nat.le_findGreatest le good
  · intro n p ns ps pd P data
    have nd:d n≠0:=ne_of_gt ((NeZero.pos p).trans_le pd)
    have good:valid n (d n) := Nat.findGreatest_of_ne_zero rfl nd
    have bnd:=good p pd
    have n1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
    dsimp only [U] at bnd
    rw [max_eq_left n1] at bnd
    exact (bound p n P data).trans
      ((mul_le_mul_of_nonneg_right bnd (price_nonneg n)).trans (price_control n p))
end SelfNormalized.ShortBand
end
end

/-! ## A simultaneous envelope and the sharpness limit -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- The pointwise minimum uses both bounds on the *same* procedure and
the same data class. There is no growth restriction on p in this estimate. -/
theorem envelope (h:Parameters ν B η β M κ K b ρ):
    ∃(S C:ℝ)(c:ℕ→ℝ),0<S ∧ 0<C ∧ (∀p,0<c p) ∧ Monotone c ∧
    ∀(n p:ℕ)[NeZero n][NeZero p](P:RowLaw p),Data S M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤
        min (c p*((1+log n)/n)) (C*Replica.cubeRate n p) := by
  choose a pos fixed using fixed_data h
  obtain ⟨C,S,cp,sp,g⟩:=Replica.coverage_all h
  let c:=fun p:ℕ=>∑i ∈ Finset.range (p+1),a i
  have cap(p:ℕ):a p≤c p:=Finset.single_le_sum (f:=a) (fun i _=>(pos i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_self p))
  refine ⟨max 1 S,C,c,zero_lt_one.trans_le (le_max_left ..),cp,fun p=>(pos p).trans_le (cap p),?_,?_⟩
  · intro p q pq
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _=>(pos i).le)
  intro n p _ _ P data
  exact le_min ((fixed p n P (data.restrict (le_max_left ..))).trans
    (mul_le_mul_of_nonneg_right (cap p) (price_nonneg n))) (g n p P (data.restrict (le_max_right ..)))

theorem relaxed_dominates (n p:ℕ)[NeZero n][NeZero p]:bandRemainder n p≤4*relaxed n p:=by
  let H:=1+log n
  let L:=1+log p
  have hn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have h:1≤H:=le_add_of_nonneg_right (log_nonneg hn)
  have l:1≤L:=le_add_of_nonneg_right (log_nonneg hp)
  have l0:0≤L:=by linarith
  have h0:0≤H:=by linarith
  have d:bandLog n p≤2*(L*H):=by
    unfold bandLog
    rw [log_mul (by linarith) (by linarith)]
    have e:1+(log n+log p)=L+H-1:=by unfold H L;ring
    rw [e];nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h),h,l]
  have dd:0≤bandLog n p:=by
    unfold bandLog
    have v:=log_nonneg (one_le_mul_of_one_le_of_one_le hn hp)
    linarith
  unfold bandRemainder relaxed
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change _≤4*(L^3+L^2*H^5)
  nlinarith only [pow_le_pow_left₀ dd d 2, mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h (show 2≤5 by decide)) (sq_nonneg L),pow_nonneg l0 3]

/-- Uniformity on one diverging range, including the signed paired crossing
at the actual recomputed quantile, with the Gaussian sharpness conclusion. -/
theorem growing_single (h:Parameters ν B η β M κ K b ρ):
    GaussianLimit ν η β ∧ ∃d:ℕ→ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀(n p:ℕ)[NeZero n][NeZero p],p≤d n→∀P:RowLaw p,Data 1 M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ bandRemainder n p ∧
      ∀a∈Icc η (1-η), |Calibration.imbalance ν P n a|≤
        bandRemainder n p+(1-a)*((1+ρ)/2)^(n-1):=by
  obtain ⟨d,de,dt,hf⟩:=growing_data h
  refine ⟨(Cone.single_cube_root h).2,d,de,dt,?_⟩
  intro n p _ _ pd P data
  have u:=hf n p pd P data
  refine ⟨u,?_⟩
  intro a ha
  have v:=(uniform_iff h.eta_pos h.eta_lt P).mp u a ha
  have w:=Calibration.correction h zero_lt_one data ha
  rw [←sub_sub_cancel (signedError ν n P a) (Calibration.imbalance ν P n a)]
  exact (abs_sub _ _).trans (add_le_add v (by rw [abs_of_nonneg w.1];exact w.2))
end SelfNormalized.ShortBand
end
end

/-! ## Second moment of the Gaussian rank via dyadic bracketing -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem levels_count (n:ℕ) [NeZero n]:
    ∃j:ℕ,(n:ℝ)≤2^j ∧ (j:ℝ)≤(1+(log 2)⁻¹)*(1+log n):=by
  have hn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pn:=zero_lt_one.trans_le hn
  have l:=log_nonneg hn
  have b:0<log 2:=log_pos (by norm_num)
  let x:=log n/log 2
  refine ⟨⌈x⌉₊,?_,?_⟩
  · apply (log_le_log_iff pn (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ b).mp (Nat.le_ceil x)
  · have u:=Nat.ceil_lt_add_one (show 0≤x from div_nonneg l b.le)
    apply u.le.trans
    unfold x
    rw [div_eq_mul_inv]
    linarith [inv_pos.mpr b]

/-- A pointwise mean-square CDF estimate suffices to control the second
moment of the probability content of the fitted interval. The data used
for the CDF and the quantile coincide. -/
theorem content_second {n p:ℕ}[NeZero p]{μ : Measure (Rows n p)} [IsProbabilityMeasure μ]
    {H : ℝ → ℝ} {ε a:ℝ} (hp:0<η) (hu:η<1/2)
    (ref:Reference H η) (mse:PointwiseMSE μ ν H η ε) (ha:a∈Icc η (1-η))
    {w:ℝ}(wp:0<w)(j:ℕ)(finish:1≤(2:ℝ)^j*w):
    (η/2)^2*(∫ x,(H (fitted ν a x)-a)^2 ∂μ)≤w^2+8*j*ε^2:=by
  let Z := fun x : Rows n p => (η/2) * |H (fitted ν a x) - a|
  have ap:=hp.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  have zm:Measurable Z:=measurable_const.mul
    ((ref.mono.measurable.comp (fitted_measurable ν ap au)).sub_const _).abs
  have zupper (x : Rows n p) : Z x ≤ η/2 := by
    have r := ref.range (fitted ν a x)
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [r.1],by linarith [r.2]⟩)
  have zp(x):0≤Z x:=by unfold Z;positivity
  let f(t:ℝ)(x:Rows n p):=(min (Z x) t)^2
  have it(t:ℝ)(tp:0<t):Integrable (f t) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((zm.min measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_min (zp x) tp.le) ((min_le_left ..).trans ((zupper x).trans (by linarith)))
  have step(d:ℝ)(dp:0<d):(∫x,f (2*d) x ∂μ)≤(∫x,f d x ∂μ)+8*ε^2:=by
    rw [←sub_le_iff_le_add',←integral_sub (it (2*d) (by positivity)) (it d dp)]
    by_cases small:d≤η/2
    · obtain ⟨l,fl⟩:=ref.hits (a-d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨r,fr⟩:=ref.hits (a+d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨ci,cm⟩:=bracket_cost_mean mse ha dp small fl fr
      have pt(x): f (2*d) x-f d x ≤ 4*bracketCost ν l r a d x:=by
        by_cases le:Z x≤d
        · dsimp [f];rw [min_eq_left (by linarith:Z x≤2*d),min_eq_left le,sub_self]
          exact mul_nonneg (by norm_num) (bracket_cost_pos ..)
        have cost:d^2≤bracketCost ν l r a d x:=by
          rcases bracket_or_cost ν x l r a dp with hit|bad
          · have rank:|H (fitted ν a x)-a|≤d:=abs_le.mpr
              ⟨by linarith only [ref.mono hit.1,fl],by linarith only [ref.mono hit.2,fr]⟩
            exact False.elim (le ((mul_le_of_le_one_left (abs_nonneg _) (by linarith:η/2≤1)).trans rank))
          exact bad
        dsimp only [f]
        nlinarith only [pow_le_pow_left₀ (le_min (zp x) (by positivity)) (min_le_right (Z x) (2*d)) 2,
          sq_nonneg (min (Z x) d),cost]
      apply (integral_mono ((it _ (by positivity)).sub (it d dp)) (ci.const_mul 4) pt).trans
      rw [integral_const_mul];linarith
    · have z(x):f (2*d) x-f d x=0:=by
        dsimp only [f];rw [min_eq_left (by linarith [zupper x]:Z x≤2*d),min_eq_left (by linarith [zupper x]:Z x≤d),sub_self]
      simp only [z,integral_zero];positivity
  have aux(k:ℕ):(∫x,f (2^k*w) x ∂μ)≤w^2+8*k*ε^2:=by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
      apply (integral_mono (it w wp) (integrable_const (w^2))
        (fun x=>pow_le_pow_left₀ (le_min (zp x) wp.le) (min_le_right ..) 2)).trans
      simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      apply (step _ (by positivity)).trans
      push_cast;linarith
  have fin:=aux j
  have eq(x):f (2^j*w) x=(η/2)^2*(H (fitted ν a x)-a)^2:=by
    unfold f
    rw [min_eq_left ((zupper x).trans ((show η/2≤1 by linarith).trans finish))]
    unfold Z;rw [mul_pow,sq_abs]
  simpa only [eq,integral_const_mul] using fin
end SelfNormalized.ShortBand
end
end

/-! ## The random cutoff on the Gaussian probability scale -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

/-- Gaussian probability content of the recomputed absolute bootstrap cube. -/
def content {n p:ℕ} [NeZero p] (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    (a:ℝ) (x:Rows n p):=curve A (fitted ν a x)

/-- Uniform in all sample sizes and dimensions. This controls the actual
random cutoff in squared rank. -/
theorem rank_square (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),
      (∫x,(content ν A a x-a)^2 ∂sample P n) ≤ C*gridRate n p :=by
  obtain ⟨C,S,cp,sp,F⟩:=Replica.actual_mse h
  have ep:=h.eta_pos
  let L:=1+(log 2)⁻¹
  have lp:0<L:=by have u:0<log 2:=log_pos (by norm_num);dsimp [L];positivity
  refine ⟨(1+8*L*C)/(η/2)^2,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac a ha
  have rp:=Replica.relaxed_pos n p
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have ref:Reference (curve A) η :=
    ⟨curve_mono A,curve_range A,fun z hz =>
      ⟨factorRadius A z,reference_level P A data.std fac (half_pos ep) hz⟩⟩
  have mse:PointwiseMSE (sample P n) ν (curve A) η (sqrt (C*relaxed n p)):=by
    intro t ht
    rw [sq_sqrt (mul_nonneg cp.le rp.le)]
    exact F n p P A data fac t ht
  obtain ⟨k,high,low⟩:=levels_count n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have stop:1≤(2:ℝ)^k*(1/(n:ℝ)):=by rw [←mul_div_assoc,mul_one,le_div_iff₀ np,one_mul];exact high
  have z:=content_second ep h.eta_lt ref mse ha (by positivity) k stop
  have u:(1/(n:ℝ))^2≤relaxed n p:=
    (pow_le_of_le_one (by positivity) (one_div_le_one_div_of_le zero_lt_one hn |>.trans (by norm_num)) (by decide:2≠0)).trans
      (relaxed_floor (NeZero.pos n) (NeZero.pos p))
  rw [sq_sqrt (mul_nonneg cp.le rp.le)] at z
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((η/2)^2)]
  apply z.trans
  have y:=mul_le_mul_of_nonneg_right low (mul_nonneg cp.le rp.le)
  change (k:ℝ)*(C*relaxed n p)≤L*(1+log n)*(C*relaxed n p) at y
  unfold gridRate
  rw [add_mul 1,one_mul,mul_assoc 8]
  exact add_le_add (u.trans (le_mul_of_one_le_right rp.le (le_add_of_nonneg_right (log_nonneg hn))))
    ((mul_le_mul_of_nonneg_left y (by norm_num: (0:ℝ)≤8)).trans_eq (by ring))
end SelfNormalized.ShortBand
end
end

/-! ## Localization of both crossing events -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ} {p n:ℕ} [NeZero p]

def stripPrice (η:ℝ):=4/η^2

/-- A bounded weight with zero first derivative at the nominal level.
It vanishes whenever the rank is at least η/2 from the level. -/
def taper (η a u:ℝ) := max 0 (1-stripPrice η*(u-a)^2)

theorem taper_range (η a u:ℝ):taper η a u∈Icc (0:ℝ) 1:=by
  unfold taper stripPrice
  exact ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem taper_support (e:0<η) {a u:ℝ}(h:taper η a u≠0):|u-a|<η/2:=by
  by_contra! hu
  apply h
  apply max_eq_left
  unfold stripPrice
  rw [div_mul_eq_mul_div]
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (by positivity)]
  have t:=pow_le_pow_left₀ (half_pos e).le hu 2
  rw [sq_abs] at t;linarith

def coreWeight (ν:ProbabilityMeasure ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(η a t:ℝ)
    (x:Rows n p):ℝ:=
  taper η a (curve A (maximum .absolute x))*
    taper η a (content ν A a x)*taper η a (wildCDF ν t x)

def plus (ν:ProbabilityMeasure ℝ) (a t:ℝ):Set (Rows n p):=
  {x | t < maximum .absolute x ∧ maximum .absolute x ≤ fitted ν a x}
def minus (ν:ProbabilityMeasure ℝ) (a t:ℝ):Set (Rows n p):=
  {x | fitted ν a x < maximum .absolute x ∧ maximum .absolute x ≤ t}

def core (ν:ProbabilityMeasure ℝ)(n:ℕ)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(η a:ℝ):ℝ:=
  let t:=factorRadius A a
  (∫x in plus ν a t,coreWeight ν A η a t x ∂sample P n)-
  (∫x in minus ν a t,coreWeight ν A η a t x ∂sample P n)

theorem core_support {A:Matrix (Fin p) (Fin p) ℝ} {a t:ℝ} {x:Rows n p}
    (ep:0<η) (h:coreWeight ν A η a t x≠0):
    |curve A (maximum .absolute x)-a|<η/2 ∧ |content ν A a x-a|<η/2 ∧
    |wildCDF ν t x-a|<η/2:=by
  exact ⟨taper_support ep (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    taper_support ep (right_ne_zero_of_mul (left_ne_zero_of_mul h)),taper_support ep (right_ne_zero_of_mul h)⟩

theorem core_difference (ν:ProbabilityMeasure ℝ) (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ) (ep:0<η) {a t:ℝ} (ap:0<a)(au:a<1) (level:curve A t=a)
    (E:Set (Rows n p))(me:MeasurableSet E)(ev:E⊆plus ν a t ∪ minus ν a t):
    |(sample P n).real E-(∫x in E,coreWeight ν A η a t x ∂sample P n)| ≤
      stripPrice η*(2*(∫x,(content ν A a x-a)^2 ∂sample P n)+∫x,errSq ν t a x ∂sample P n):=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let u:=fun x:Rows n p=>curve A (maximum .absolute x)
  let v:=content (n:=n) ν A a
  let w:=wildCDF (n:=n) (p:=p) ν t
  let f:=coreWeight (n:=n) ν A η a t
  have vm:Measurable v:=(curve_mono A).measurable.comp (fitted_measurable ν ap au)
  have um:Measurable u:=(curve_mono A).measurable.comp TwoRunLaws.absolute_max_measurable
  have wm:Measurable w:=wildCDF_measurable ν t
  have ht:Measurable (taper η a):=by unfold taper;fun_prop
  have fm:Measurable f:=((ht.comp um).mul (ht.comp vm)).mul (ht.comp wm)
  have lim(x):f x∈Icc (0:ℝ) 1:=by
    have z(i j:ℝ)(hi:i∈Icc (0:ℝ) 1)(hj:j∈Icc (0:ℝ) 1):i*j∈Icc (0:ℝ) 1:=
      ⟨mul_nonneg hi.1 hj.1,mul_le_one₀ hi.2 hj.1 hj.2⟩
    exact z _ _ (z _ _ (taper_range ..) (taper_range ..)) (taper_range ..)
  have fi:Integrable f μ:=by
    apply (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (lim x).1];exact (lim x).2
  have vi:Integrable (fun x=>(v x-a)^2) μ:=by
    refine (integrable_const (1:ℝ)).mono' ((vm.sub_const a).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    have m:v x∈Icc (0:ℝ) 1:=curve_range A _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [m.1],by linarith [m.2]⟩)
  have wi:=errSq_integrable μ ν t a
  let D:=stripPrice η
  have dp:0≤D:=by unfold D stripPrice;positivity
  have comp(x:Rows n p)(hx:x∈E):|u x-a|≤|v x-a|:=by
    have z:=curve_mono A
    rcases ev hx with g|g
    · have l:a≤u x:=level.symm.le.trans (z g.1.le)
      have r:u x≤v x:=z g.2
      rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr (l.trans r))]
      linarith
    · have l:v x≤u x:=z g.1.le
      have r:u x≤a:=(z g.2).trans level.le
      rw [abs_of_nonpos (sub_nonpos.mpr r),abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
      linarith
  have bd(x:Rows n p)(hx:x∈E):1-f x≤D*(2*(v x-a)^2+errSq ν t a x):=by
    have q(i:ℝ):1-taper η a i≤D*(i-a)^2:=sub_le_comm.mp (le_max_right 0 (1-D*(i-a)^2))
    have l:=taper_range η a (u x)
    have r:=taper_range η a (v x)
    have s:=taper_range η a (w x)
    have u1:=pow_le_pow_left₀ (abs_nonneg _) (comp x hx) 2
    rw [sq_abs,sq_abs] at u1
    change 1-taper η a (u x)*taper η a (v x)*taper η a (w x) ≤ D*(2*(v x-a)^2+(w x-a)^2)
    linarith only [q (u x),q (v x),q (w x),mul_le_mul_of_nonneg_left u1 dp,
      mul_nonneg (sub_nonneg.mpr l.2) (sub_nonneg.mpr r.2),
      mul_nonneg (sub_nonneg.mpr (mul_le_one₀ l.2 r.1 r.2)) (sub_nonneg.mpr s.2)]
  have gi:=((vi.const_mul 2).add wi).const_mul D
  have g(x):0≤D*(2*(v x-a)^2+errSq ν t a x):=by unfold errSq;positivity
  have c:(μ.real E-∫x in E,f x ∂μ)=(∫x in E,1-f x ∂μ):=by
    rw [integral_sub (integrable_const _) fi.integrableOn];simp
  change |μ.real E-∫x in E,f x ∂μ|≤_
  rw [c,abs_of_nonneg (integral_nonneg (fun x=>sub_nonneg.mpr (lim x).2))]
  apply (setIntegral_mono_on ((integrable_const (1:ℝ)).sub fi).integrableOn gi.integrableOn me bd).trans
  apply (setIntegral_le_integral gi (ae_of_all _ g)).trans
  dsimp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (vi.const_mul 2) wi,integral_const_mul]
end SelfNormalized.ShortBand
end
end

/-! ## Signed expansion with a uniform remainder -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem grid_lower (n p:ℕ)[NeZero n][NeZero p]:relaxed n p≤gridRate n p:=
  le_mul_of_one_le_right (Replica.relaxed_pos n p).le (le_add_of_nonneg_right
    (log_nonneg (by exact_mod_cast NeZero.pos n)))

/-- The error of the localized signed expansion is uniform even without
a growth restriction on p. Both probabilities have the same nonnegative
taper. Their difference retains the sign. -/
theorem core_expansion (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),
    |signedError ν n P a-core ν n P A η a|≤C*gridRate n p:=by
  obtain ⟨C,S,cp,sp,F⟩:=Replica.actual_mse h
  obtain ⟨D,T,dp,tp,G⟩:=rank_square h
  obtain ⟨J,U,jp,up,H⟩:=error_minus_crossing h
  have ep:=h.eta_pos
  have e0:0≤stripPrice η:=by unfold stripPrice;positivity
  refine ⟨J+2*stripPrice η*(2*D+C),max S (max T U),by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A data fac a ha
  let t:=factorRadius A a
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  have ref:curve A t=a:=reference_level P A data.std fac ep ha
  have ht:curve A t∈Icc (η/2) (1-η/2):=by rw [ref];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have u:=F n p P A (data.restrict (le_max_left ..)) fac t ht
  rw [ref] at u
  have y:=G n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac a ha
  have z:=H n p P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac a ha
  have m:=fitted_measurable (n:=n) (p:=p) ν ap au
  have s:Measurable (fun x:Rows n p=>maximum .absolute x):=TwoRunLaws.absolute_max_measurable
  have p1:=core_difference (n:=n) ν P A ep ap au ref (plus ν a t)
    ((measurableSet_lt measurable_const s).inter (measurableSet_le s m)) Set.subset_union_left
  have p2:=core_difference (n:=n) ν P A ep ap au ref (minus ν a t)
    ((measurableSet_lt m s).inter (measurableSet_le s measurable_const)) Set.subset_union_right
  have r:=mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left y (by norm_num:(0:ℝ)≤2))
      (u.trans (mul_le_mul_of_nonneg_left (grid_lower n p) cp.le))) e0
  have a1:=abs_le.mp (p1.trans r)
  have a2:=abs_le.mp (p2.trans r)
  have a3:=abs_le.mp (z.trans (mul_le_mul_of_nonneg_left (grid_lower n p) jp.le))
  dsimp only [core,plus,minus]
  unfold crossing at a3
  dsimp only [plus,minus,t] at a1 a2
  exact abs_le.mpr ⟨by linarith only [a1.1,a2.2,a3.1],by linarith only [a1.2,a2.1,a3.2]⟩
end SelfNormalized.ShortBand
end
end

/-! ## Localization without the extra logarithm -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ} {p n:ℕ} [NeZero p]

/-- The three ranks are measured on the original observations. -/
def nearLevel (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ) (a d:ℝ):
    Set (Rows n p):=
  {x| |curve A (maximum .absolute x)-a|≤d ∧ |content ν A a x-a|≤d ∧
    |wildCDF ν (factorRadius A a) x-a|≤d}

def nearCross (ν:ProbabilityMeasure ℝ) (n:ℕ) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    (a d:ℝ):ℝ:=
  (sample P n).real (plus ν a (factorRadius A a)∩nearLevel ν A a d)-
  (sample P n).real (minus ν a (factorRadius A a)∩nearLevel ν A a d)

theorem local_crossing (ν:ProbabilityMeasure ℝ) (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ) {a d l r ε:ℝ}
    (ha:a∈Icc η (1-η))(dp:0<d)(dh:d≤η/2)
    (lo:curve A l=a-d)(hi:curve A r=a+d)(mid:curve A (factorRadius A a)=a)
    (mse:PointwiseMSE (sample P n) ν (curve A) η ε):
    |crossing ν n P a (factorRadius A a)-nearCross ν n P A a d| ≤ 3*ε^2/d^2:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let t:=factorRadius A a
  let b:Rows n p→ℝ:=bracketCost ν l r a d
  let f:Rows n p→ℝ:=errSq ν t a
  let bad:Set (Rows n p):={x|d^2≤b x+f x}
  obtain ⟨bi,bm⟩:=bracket_cost_mean mse ha dp dh lo hi
  have fi:Integrable f μ:=errSq_integrable μ ν t a
  have fm:(∫x,f x ∂μ)≤ε^2:=by
    have u:=mse t (by rw [show curve A t=a from mid];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩)
    rw [show curve A t=a from mid] at u
    exact u
  have fp(x):0≤f x:=sq_nonneg _
  have bp(x):0≤b x:=bracket_cost_pos ..
  have m:μ.real bad≤3*ε^2/d^2:=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x=>b x+f x)
      (ae_of_all _ (fun x=>add_nonneg (bp x) (fp x))) (bi.add fi) (d^2)).trans
    rw [integral_add bi fi]
    change (∫x,b x ∂μ)+(∫x,f x ∂μ)≤_
    change (∫x,b x ∂μ)≤_ at bm
    linarith only [bm,fm]
  have active(x:Rows n p)(hx:x∈plus ν a t ∪ minus ν a t)(good:x∉bad):x∈nearLevel ν A a d:=by
    have fee:b x+f x<d^2:=lt_of_not_ge good
    have fit:l≤fitted ν a x ∧ fitted ν a x≤r:=
      (bracket_or_cost ν x l r a dp).resolve_right (not_le.mpr ((le_add_of_nonneg_right (fp x)).trans_lt fee))
    have hz:|content ν A a x-a|≤d:=by
      unfold content
      exact abs_le.2 ⟨by linarith only [curve_mono A fit.1,lo],by linarith only [curve_mono A fit.2,hi]⟩
    refine ⟨?_,hz,?_⟩
    · have aa:=abs_le.mp hz
      unfold content at aa
      change curve A t=a at mid
      rcases hx with g|g
      · exact abs_le.2 ⟨by linarith only [curve_mono A g.1.le,mid,dp],by linarith only [curve_mono A g.2,aa.2]⟩
      · exact abs_le.2 ⟨by linarith only [curve_mono A g.1.le,aa.1],by linarith only [curve_mono A g.2,mid,dp]⟩
    · apply (sq_le_sq₀ (abs_nonneg _) dp.le).mp
      rw [sq_abs];exact ((le_add_of_nonneg_left (bp x)).trans_lt fee).le
  have delta (E:Set (Rows n p))(ev:E⊆plus ν a t ∪ minus ν a t):
      μ.real E-μ.real (E∩nearLevel ν A a d)∈Set.Icc (0:ℝ) (3*ε^2/d^2):=by
    refine ⟨sub_nonneg.mpr (measureReal_mono Set.inter_subset_left),?_⟩
    have inc:E⊆(E∩nearLevel ν A a d)∪bad:=by
      intro x hx
      by_cases h:x∈bad
      · exact Or.inr h
      exact Or.inl ⟨hx,active x (ev hx) h⟩
    exact sub_le_iff_le_add'.mpr ((measureReal_mono inc).trans
      ((measureReal_union_le ..).trans (add_le_add le_rfl m)))
  have u:=delta _ Set.subset_union_left
  have v:=delta _ Set.subset_union_right
  change |(μ.real (plus ν a t)-μ.real (minus ν a t))-
    (μ.real (plus ν a t∩nearLevel ν A a d)-μ.real (minus ν a t∩nearLevel ν A a d))|≤_
  exact abs_le.mpr ⟨by linarith only [u.1,v.2],by linarith only [u.2,v.1]⟩

theorem near_expansion (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),∀d:ℝ,0<d→d≤η/2→
    |signedError ν n P a-nearCross ν n P A a d|≤ C*relaxed n p/d^2:=by
  obtain ⟨C,S,cp,sp,F⟩:=Replica.actual_mse h
  obtain ⟨J,T,jp,tp,H⟩:=error_minus_crossing h
  refine ⟨J+3*C,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A data fac a ha d dp de
  have rp:=Replica.relaxed_pos n p
  have ep:=h.eta_pos
  have mse:PointwiseMSE (sample P n) ν (curve A) η (sqrt (C*relaxed n p)):=by
    intro t ht
    rw [sq_sqrt (mul_nonneg cp.le rp.le)]
    exact F n p P A (data.restrict (le_max_left ..)) fac t ht
  have ref:Reference (curve A) η :=
    ⟨curve_mono A,curve_range A,fun z hz =>
      ⟨factorRadius A z,reference_level P A data.std fac (half_pos ep) hz⟩⟩
  obtain ⟨l,lo⟩:=ref.hits (a-d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨r,hi⟩:=ref.hits (a+d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have u:=local_crossing ν P A ha dp de lo hi (reference_level P A data.std fac ep ha) mse
  rw [sq_sqrt (mul_nonneg cp.le rp.le)] at u
  have w:=H n p P A (data.restrict (le_max_right ..)) fac a ha
  apply (abs_sub_le _ _ _).trans ((add_le_add w u).trans _)
  rw [add_mul,add_div,mul_assoc 3]
  refine add_le_add ?_ le_rfl
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ dp.le (by linarith [h.eta_lt]))
end SelfNormalized.ShortBand
end
end

/-! ## A criterion beyond the growing dimension threshold -/

section
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem triangle_bound {x y u v:ℝ} (a:|x-y|≤u) (b:|y|≤v): |x|≤u+v:=
  (by simpa using (abs_add_le (x-y) y).trans (add_le_add a b))

theorem single_unit (h:Parameters ν B η β M κ K b ρ) (n p:ℕ) [NeZero p] (P:RowLaw p) :
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ 1:=by
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  apply (uniform_iff h.eta_pos h.eta_lt P).mpr
  intro a ha
  have ev:0≤coverage P (wildSingle (n:=n) ν .absolute) a ∧ coverage P (wildSingle (n:=n) ν .absolute) a≤1:=
    ⟨measureReal_nonneg,measureReal_le_one (μ:=sample P n)⟩
  unfold signedError
  exact abs_le.2 ⟨by linarith [h.eta_pos,ha.2],by linarith [h.eta_pos,ha.1]⟩

theorem at_half (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),
    |signedError ν n P a-nearCross ν n P A a (η/2)|≤ C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,H⟩:=near_expansion h
  have ep:=h.eta_pos
  refine ⟨C/(η/2)^2,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac a ha
  rw [div_mul_eq_mul_div]
  exact H n p P A data fac a ha _ (half_pos ep) le_rfl

/-- A necessary and sufficient condition at the relaxed rate. The only
remaining estimate concerns the localized difference of two probabilities
beyond a growing dimension threshold. -/
def CentralBalance (d:ℕ→ℕ) (ν:ProbabilityMeasure ℝ) (η β M κ K b ρ:ℝ):Prop:=
  ∃ C S:ℝ,0<C ∧ 0<S ∧ ∃N:ℕ,∀ (n p:ℕ) [NeZero n] [NeZero p],
    N≤n→d n<p→(p:ℝ)≤exp ((n:ℝ)^β)→
    ∀ (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),
    |nearCross ν n P A a (η/2)|≤C*relaxed n p

theorem tail_iff (h:Parameters ν B η β M κ K b ρ):
    ∃d:ℕ→ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      (Upper relaxed ν η β M κ K b ρ ↔ CentralBalance d ν η β M κ K b ρ):=by
  obtain ⟨d,dm,dt,small⟩:=growing_data h
  obtain ⟨J,T,jp,tp,expansion⟩:=at_half h
  refine ⟨d,dm,dt,?_⟩
  constructor
  · rintro ⟨C,S,cp,sp,H⟩
    refine ⟨J+C,max T S,by positivity,tp.trans_le (le_max_left ..),0,?_⟩
    intro n p _ _ _ _ dim P A data fac a ha
    have z:=expansion n p P A (data.restrict (le_max_left ..)) fac a ha
    rw [abs_sub_comm] at z
    have u:=(uniform_iff h.eta_pos h.eta_lt P).mp (H n p dim P (data.restrict (le_max_right ..))) a ha
    rw [add_mul]
    exact triangle_bound z u
  · rintro ⟨C,S,cp,sp,N,H⟩
    let G:=4+(N:ℝ)+(J+C)
    refine ⟨G,max 1 (max T S),by unfold G;positivity,zero_lt_one.trans_le (le_max_left ..),?_⟩
    intro n p _ _ dim P data
    have gp:0≤relaxed n p:=(Replica.relaxed_pos n p).le
    by_cases low:p≤d n
    · have L:=small n p low P (data.restrict (le_max_left ..))
      apply (L.trans (relaxed_dominates n p)).trans
      exact mul_le_mul (by unfold G;linarith [Nat.cast_nonneg (α:=ℝ) N]) (le_refl (relaxed n p))
        (Replica.relaxed_pos n p).le (by unfold G;positivity)
    by_cases hi:N≤n
    · obtain ⟨A,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
      apply (uniform_iff h.eta_pos h.eta_lt P).mpr
      intro a ha
      have z:=expansion n p P A (data.restrict ((le_max_left ..).trans (le_max_right ..))) fac a ha
      have u:=H n p hi (lt_of_not_ge low) dim P A (data.restrict ((le_max_right ..).trans (le_max_right ..))) fac a ha
      apply (triangle_bound z u).trans
      rw [←add_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) gp
    have q:1/(n:ℝ)≤relaxed n p:=(relaxed_floor (NeZero.pos n) (NeZero.pos p)).trans (le_refl (relaxed n p))
    have p0:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have pn:(n:ℝ)≤N:=by exact_mod_cast (le_of_lt (lt_of_not_ge hi))
    apply (single_unit h n p P).trans
    exact le_trans (le_of_eq (by field_simp:(1:ℝ)=(n:ℝ)*(1/(n:ℝ))))
      (mul_le_mul (by unfold G;linarith) q (by positivity) (by unfold G;positivity))

/-- If the stated logarithmic relaxation fails, any proposed constants
C and S admit violations with n and p arbitrarily large. -/
theorem large_witness (h:Parameters ν B η β M κ K b ρ)
    (failure:¬Upper relaxed ν η β M κ K b ρ) :
    ∃d:ℕ→ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
    ∀(C S:ℝ),0<C→0<S→∀N:ℕ,∃(n p:ℕ) (_:NeZero n) (_:NeZero p),
    N≤n ∧ N≤p ∧ d n<p ∧ (p:ℝ)≤exp ((n:ℝ)^β) ∧
    ∃(P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P ∧
      (∀i j,(∑l,A i l*A j l)=correl P i j) ∧ ∃a∈Icc η (1-η),
      C*relaxed n p < |nearCross ν n P A a (η/2)|:=by
  obtain ⟨d,dm,dt,e⟩:=tail_iff h
  refine ⟨d,dm,dt,?_⟩
  intro C S cp sp N
  obtain ⟨m,ge⟩:=eventually_atTop.1 (dt.eventually_ge_atTop N)
  by_contra no
  apply failure
  apply e.mpr
  refine ⟨C,S,cp,sp,max m N,?_⟩
  intro n p ni pi hi hd dim P A data fac a ha
  apply le_of_not_gt
  intro bad
  exact no ⟨n,p,ni,pi,(le_max_right ..).trans hi,(ge n ((le_max_left ..).trans hi)).trans hd.le,
    hd,dim,P,A,data,fac,a,ha,bad⟩
end SelfNormalized.ShortBand
end
end
