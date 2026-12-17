import ExtremeQuantileScale
namespace SelfNormalized.BetaThreshold
open Filter Real MeasureTheory ProbabilityTheory Set ScalarEdgeworth CriticalProducts DeletedGaussianTail Specification
open scoped Topology
noncomputable section
theorem threshold_diverges {L:ℝ} (p : ℕ → ℕ) (x : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hq : Tendsto (fun n => (p n : ℝ) * survival (gaussianReal 0 1) (x n)) atTop (𝓝 L)) :
    Tendsto x atTop atTop := by
  have hN : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hq0 : Tendsto (fun n => survival (gaussianReal 0 1) (x n)) atTop (𝓝 0) := by
    apply (hq.div_atTop hN).congr'
    filter_upwards [hp.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (p n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    change (p n : ℝ)*_/(p n : ℝ) = _
    field_simp
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hq0.eventually_lt_const (gaussian_survival_pos a)] with n hn
  by_contra! h
  have hm : StrictMono gaussianCdf := strictMono_of_deriv_pos fun y => by
    rw [(cdf_derivative y).deriv]; exact gaussianPDFReal_pos 0 1 y one_ne_zero
  change 1-gaussianCdf (x n) < 1-gaussianCdf a at hn
  linarith [hm h]

/-- The threshold with p times its exceedance probability asymptotic to two
has x²/(log p) tending to two. -/
theorem gaussian_threshold_scale {L:ℝ} (lp:0<L) (p : ℕ → ℕ) (x : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hq : Tendsto (fun n => (p n : ℝ) * survival (gaussianReal 0 1) (x n)) atTop (𝓝 L)) :
    Tendsto (fun n => (x n)^2/Real.log (p n)) atTop (𝓝 2) := by
  let q := fun n => survival (gaussianReal 0 1) (x n)
  let M := fun n => density (x n) / x n / q n
  let K := (Real.sqrt (2*Real.pi))⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  have hx := threshold_diverges p x hp hq
  have hi : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have h2 : Tendsto (fun n => (x n)⁻¹^2) atTop (𝓝 0) := by simpa using hi.pow 2
  have hM : Tendsto M atTop (𝓝 1) := gaussian_mills.comp hx
  have hMl : Tendsto (fun n => Real.log (M n)) atTop (𝓝 0) := by
    simpa only [Real.log_one] using hM.log (by norm_num)
  have hqL := hq.log lp.ne'
  have hrest := (((hqL.sub_const (Real.log K)).add hMl).mul h2)
  simp only [mul_zero] at hrest
  have hlogx : Tendsto (fun n => Real.log (x n) * (x n)⁻¹^2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hi
    · filter_upwards [hx.eventually (eventually_ge_atTop 1)] with n hn
      exact mul_nonneg (Real.log_nonneg hn) (sq_nonneg _)
    · filter_upwards [hx.eventually (eventually_ge_atTop 1)] with n hn
      have hpos : 0 < x n := by linarith
      calc
        _ ≤ (x n) * (x n)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hpos).trans (by linarith)) (sq_nonneg _)
        _ = _ := by field_simp; ring
  have hl : Tendsto (fun n => Real.log (p n) / (x n)^2) atTop (𝓝 (1/2)) := by
    have ha := (hrest.add hlogx).const_add (1/2)
    simp only [zero_add,add_zero] at ha
    apply ha.congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 0),hp.eventually (eventually_ge_atTop 1)] with n hn hpn
    have hpos : 0 < q n := gaussian_survival_pos _
    have hpi : (p n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpn
    have hm : Real.log (M n) = Real.log K - (x n)^2/2 - Real.log (x n) - Real.log (q n) := by
      dsimp only [M]
      have hf : density (x n) ≠ 0 := (gaussianPDFReal_pos 0 1 (x n) one_ne_zero).ne'
      have hK0 : (Real.sqrt (2*Real.pi))⁻¹ ≠ 0 := hK.ne'
      rw [Real.log_div (div_ne_zero hf hn.ne') hpos.ne', Real.log_div hf hn.ne',
          density_closed, Real.log_mul hK0 (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [K]; ring
    change 1/2+((Real.log ((p n : ℝ)*q n) - Real.log K + Real.log (M n)) * (x n)⁻¹^2
      + Real.log (x n)*(x n)⁻¹^2) = _
    rw [hm, Real.log_mul hpi hpos.ne']
    field_simp; ring
  simpa [div_eq_mul_inv, mul_comm] using hl.inv₀ (by norm_num : (1/2:ℝ) ≠ 0)

private abbrev N01 := gaussianReal 0 1
private def r (x : ℝ) := survival N01 x

private theorem tail_zero : Tendsto r atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top N01 univ)).comp (tendsto_measure_Iic_atTop N01)
  have h' : Tendsto gaussianCdf atTop (𝓝 1) := by simpa [N01,gaussianCdf,Function.comp_def] using h
  simpa [r,survival,gaussianCdf,N01] using (tendsto_const_nhds (x:=(1:ℝ))).sub h'

def ustar (L:ℝ) (p : ℕ) : ℝ := by
  classical
  exact if H : ∃ x : ℝ, (p:ℝ)*r x = L then H.choose else 0

theorem ustar_eq (L:ℝ) (lp:0<L) : ∀ᶠ p : ℕ in atTop, (p:ℝ)*r (ustar L p)=L := by
  have hr0 : 0 < r 0 := gaussian_survival_pos 0
  have hp : Tendsto (fun p : ℕ => (p:ℝ)*r 0) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hr0
  filter_upwards [hp.eventually_gt_atTop L, eventually_gt_atTop 0] with p hlarge hp0
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp0
  have hh : Tendsto (fun x => (p:ℝ)*r x) atTop (𝓝 0) := by simpa using tail_zero.const_mul (p:ℝ)
  obtain ⟨v,hv,hv'⟩ := ((hh.eventually_lt_const (lp)).and (eventually_ge_atTop 0)).exists
  have hcont : Continuous r := continuous_const.sub (show Continuous gaussianCdf from
    (continuous_iff_continuousAt.mpr fun x => (cdf_derivative x).continuousAt))
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc' hv' (continuous_const.mul hcont).continuousOn ⟨hv.le,hlarge.le⟩
  have h : ∃ x : ℝ, (p:ℝ)*r x=L := ⟨w,hw⟩
  rw [ustar, dif_pos h]; exact h.choose_spec


theorem cubic {L:ℝ} (lp:0<L) (p:ℕ→ℕ) (x:ℕ→ℝ) (hp:Tendsto p atTop atTop)
 (q:Tendsto (fun n=>(p n:ℝ)*Q (x n)) atTop (𝓝 L)):
 Tendsto (fun n=>(x n)^3/(ell (p n))^(3/2:ℝ)) atTop (𝓝 ((2:ℝ)^(3/2:ℝ))):=by
 have hx:=threshold_diverges p x hp q
 have H:=gaussian_threshold_scale lp p x hp q
 have l:Tendsto (fun n=>log (p n:ℝ)) atTop atTop:=tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
 have Lg:Tendsto (fun n=>ell (p n)) atTop atTop:=tendsto_atTop_add_const_left _ _ l
 have ratio:Tendsto (fun n=>log (p n:ℝ)/ell (p n)) atTop (𝓝 1):=by
   have h:=(tendsto_const_nhds (x:=(1:ℝ))).sub Lg.inv_tendsto_atTop
   rw [sub_zero] at h
   apply h.congr'
   filter_upwards [Lg.eventually_gt_atTop 0] with n pos
   field_simp [pos.ne'];unfold ell;ring
 have h:=H.mul ratio
 rw [mul_one] at h
 have R:=h.rpow_const (p:=(3/2:ℝ)) (Or.inl (by norm_num))
 apply R.congr'
 filter_upwards [hp.eventually_gt_atTop 1,hx.eventually_gt_atTop 0,Lg.eventually_gt_atTop 0] with n pn xp ep
 change (_ / _ * (_ / _)) ^ _ = _
 rw [div_mul_div_cancel₀ (log_pos (show (1:ℝ)<p n by exact_mod_cast pn)).ne',div_rpow (sq_nonneg _) ep.le,
    ←rpow_natCast (x n) 2,←rpow_mul xp.le]
 norm_num
 rw [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
end
end SelfNormalized.BetaThreshold
