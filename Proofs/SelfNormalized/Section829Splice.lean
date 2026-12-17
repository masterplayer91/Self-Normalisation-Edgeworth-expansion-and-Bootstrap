import SelfNormalized.Section829Window

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

omit [NeZero p] in
theorem freq_splice {g:NumSpace p→ℂ} (gi:Integrable g volume)
    (bn:0≤B) (cn:0≤c) (dn:0≤D) (size:(2*c)^2≤n)
    (low:∀z,‖g z‖≤B*freqWindow z)
    (high:∀z,c*log n≤min (n:ℝ) (firstEnergy (z,0)) → ‖g z‖≤D/(n:ℝ)^tailPower p)
    (cut:∀z,(n:ℝ)^4<‖z‖→g z=0):
    ‖∫z,g z‖≤ B*(logBoxCost p*((2*(1+c))^2*(1+log n)^2))+
      D*freqVolume p/(n:ℝ)^4:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let R:=√(c*log n)
  have rn:0≤R:=sqrt_nonneg _
  let V:=freqSet p R
  let U:=freqSet p ((n:ℝ)^4)
  let l:=fun z:NumSpace p=>B*freqWindow z
  let e:=fun _:NumSpace p=>D/(n:ℝ)^tailPower p
  obtain ⟨i,h⟩:=window_charge p rn
  have li:Integrable (V.indicator l) volume:=
    (integrable_indicator_iff (freq_meas p R)).mpr (i.const_mul _)
  have ei:Integrable (U.indicator e) volume:=
    (integrable_indicator_iff (freq_meas p _)).mpr
      (integrableOn_const.mpr (Or.inr (freq_compact p _).measure_lt_top))
  obtain ⟨le,bd⟩:=window_radius cn size
  have upper (z:NumSpace p):‖g z‖ ≤ V.indicator l z+U.indicator e z:=by
    have b:0≤U.indicator e z:=indicator_nonneg (fun _ _=>by unfold e;positivity) _
    by_cases f:z∈V
    · rw [indicator_of_mem f]
      exact (low z).trans (le_add_of_nonneg_right b)
    rw [indicator_of_not_mem f,zero_add]
    by_cases o:z∈U
    · have q:R<‖z‖:=lt_of_not_ge f
      have lq:c*log n≤‖z‖^2:=by
        rw [←sq_sqrt (mul_nonneg cn (log_natCast_nonneg n))]
        exact pow_le_pow_left₀ rn q.le _
      rw [indicator_of_mem o]
      exact high z (le_min le (lq.trans (norm_first z)))
    rw [cut z (lt_of_not_ge o),norm_zero];exact b
  refine (norm_integral_le_integral_norm _).trans ((integral_mono gi.norm (li.add ei) upper).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add li ei]
  unfold U V
  rw [integral_indicator (freq_meas p R),integral_indicator (freq_meas p _)]
  apply add_le_add
  · unfold l
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left bd
      (logBoxCost_pos p).le)) bn
  unfold e
  rw [setIntegral_const,smul_eq_mul,freq_mass p (by positivity),tailPower,pow_add,pow_mul]
  apply le_of_eq
  field_simp
  <;>ring

#print axioms freq_splice

end SelfNormalized.TwoRunBounds.Pop
end
