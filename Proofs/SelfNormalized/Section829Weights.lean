import SelfNormalized.Section829Transform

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

def plain (n p:ℕ):Rows n p→ℝ:=fun _=>1
def Allowed (u:Rows n p→ℝ):Prop:=u=plain n p ∨ u=sixthWidth

variable {g:Mode n p} {u:Rows n p→ℝ}
omit [NeZero p] in
theorem Allowed.data (hm:momentBound P 6 M) (h:Allowed u):
    Measurable u ∧ Integrable u (sample P n):=by
  rcases h with h|h <;> rw [h]
  · exact ⟨measurable_const,integrable_const _⟩
  exact ⟨sixthWidth_measurable,(sixthWidth_mean P M hm).1⟩

omit [NeZero p] in
theorem mode_low (hm:momentBound P 6 M) (bn:0≤B)
    (u:Rows n p→ℝ) (g:Mode n p)
    (h:∀z x, |u x| * ‖g z x‖ ≤ B*freqWindow z*sixthWidth x) (z:NumSpace p):
    ‖meanMode P u g z‖ ≤ (B*(1+p*|M|)/(n:ℝ)^2)*freqWindow z:=by
  have nn:=window_nn z
  obtain ⟨i,e⟩:=sixthWidth_mean (n:=n) P M hm
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _=>norm_nonneg _) (i.const_mul (B*freqWindow z)) ?_).trans ?_)
  · filter_upwards with x
    simp only [norm_mul,rawWave,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs]
    exact h z x
  rw [integral_const_mul]
  have a:=e.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self M) (Nat.cast_nonneg p)))
      (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring)

def cutoffSlope (p i:ℕ) (b ρ:ℝ):ℝ:=
  (highPower p (liftExp p i) (tailPower p):ℝ)/damping b ρ

omit [NeZero n] in
theorem mode_high (P:RowLaw p) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (i:ℕ):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],liftStart p≤n →
      ∀(u:Rows n p→ℝ)(g:Mode n p),Allowed u → BandMode g i →
      ∀z:NumSpace p,cutoffSlope p i b ρ*log n≤min (n:ℝ) (firstEnergy (z,0)) →
      ‖meanMode P u g z‖≤C/(n:ℝ)^tailPower p:=by
  obtain ⟨C,cp,h⟩:=high_profile P hm gap bp ru (liftExp p i) (tailPower p)
  refine ⟨C,cp,?_⟩
  intro n inst large u g hu hg z hz
  obtain ⟨G,gm,m,j,a,l,f⟩:=(hg.lip z).full large
  unfold cutoffSlope at hz
  rw [div_mul_eq_mul_div] at hz
  have q:=h n z hz G m j a l f
  simp_rw [gm] at q
  rcases hu with e|e <;>rw [e]
  · simpa only [meanMode,plain,Complex.ofReal_one,one_mul] using q.1
  exact q.2

#print axioms mode_low
#print axioms mode_high

end SelfNormalized.TwoRunBounds.Pop
end
