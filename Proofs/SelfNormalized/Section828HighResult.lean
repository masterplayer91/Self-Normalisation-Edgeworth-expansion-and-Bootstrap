import SelfNormalized.Section828Decay

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

omit [NeZero n] in
/-- Any prescribed negative power beyond the logarithmic frequency cutoff.
The nuisance function can change with n and the numerator frequency. -/
theorem high_profile (P:RowLaw p) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (A k:ℕ):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],∀z:NumSpace p,
    (highPower p A k:ℝ)*log n/damping b ρ≤min (n:ℝ) (firstEnergy (z,0)) →
    ∀f:Moments p→ℂ,Measurable f → Integrable f volume →
    (∀v,‖f v‖≤(n:ℝ)^A) → (∀v u,‖f v-f u‖≤(n:ℝ)^A*‖v-u‖) →
    (∫v,‖f v‖)≤(n:ℝ)^A →
      ‖∫x,rawWave z x*f (nonlin x) ∂sample P n‖≤C/(n:ℝ)^k ∧
      ‖∫x,(sixthWidth x:ℂ)*rawWave z x*f (nonlin x) ∂sample P n‖≤C/(n:ℝ)^k:=by
  obtain ⟨c,cp,est⟩:=nonlinear_damping P hm gap bp ru
  let d:=damping b ρ
  let U₀:=(1+p*|M|)*exp d
  let D₀:=1+p*|M|+U₀
  have un:0<U₀:=by unfold U₀;positivity
  have dp:0<D₀:=by unfold D₀;positivity
  have dl:1≤D₀:=by unfold D₀;linarith [show 0≤p*|M| by positivity]
  have bl:0≤ballSize p:=measureReal_nonneg
  refine ⟨highBill p D₀ c,by unfold highBill;positivity,?_⟩
  intro n inst z hz f fm fi fb fl fr
  have nn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sq:1≤(n:ℝ)^2:=one_le_pow₀ nn
  have h:=est n (n^(A+k)) (pow_pos (NeZero.pos n) _) z f _ _ (by positivity:(0:ℝ)≤(n:ℝ)^A)
    (by positivity:(0:ℝ)≤(n:ℝ)^A) fm fi fb fl
  let t:=exp (-d*min (n:ℝ) (firstEnergy (z,0)))
  have tn:0<t:=exp_pos _
  have e:t≤1/((n:ℝ)^highPower p A k):=high_decay (damping_pos bp ru) hz
  have f₀:0≤∫v,‖f v‖:=integral_nonneg (fun _=>norm_nonneg _)
  have ww:(1+p*M)/(n:ℝ)^2≤D₀:=by
    refine (div_le_iff₀ (by positivity:0<(n:ℝ)^2)).mpr ?_
    refine le_trans ?_ (le_mul_of_one_le_right dp.le sq)
    unfold D₀
    linarith only [un,mul_le_mul_of_nonneg_left (le_abs_self M) (Nat.cast_nonneg p)]
  have uu:U₀/(n:ℝ)^2≤D₀:=by
    refine (div_le_self un.le sq).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  have ht:U₀/(n:ℝ)^2*t≤D₀/((n:ℝ)^highPower p A k):=by
    exact (mul_le_mul uu e tn.le dp.le).trans_eq (by ring)
  exact ⟨h.1.trans (high_bill nn dp.le cp.le dl tn.le f₀ fr
    (e.trans (div_le_div_of_nonneg_right dl (by positivity)))),
    h.2.trans (high_bill nn dp.le cp.le ww (mul_nonneg (by positivity) tn.le) f₀ fr ht)⟩

#print axioms high_profile

end SelfNormalized.TwoRunBounds.Pop
end
