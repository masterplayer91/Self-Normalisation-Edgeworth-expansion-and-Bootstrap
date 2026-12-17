import HD44.NormalPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

def mills (s : ℝ) := exp (-s^2/2)/s
def bottom := dens0*exp (-2)
def topPad := 16*dens0*exp 1

theorem mills_pos (sp : 0 < s) : 0 < mills s := by unfold mills; positivity
theorem bottom_pos : 0 < bottom := mul_pos dens0_pos (exp_pos _)
theorem top_pos : 0 < topPad := by have := dens0_pos; unfold topPad; positivity

theorem mass_lower (sl : 1 ≤ s) : bottom * mills s ≤ mass s := by
  have sp := zero_lt_one.trans_le sl
  have ip : 0 < 1/s := by positivity
  have iu : 1/s ≤ 1 := (div_le_one sp).mpr sl
  have v : Set.Ioc s (s+1/s) ⊆ band s := fun x h => ⟨h.1,by linarith [h.2]⟩
  refine le_trans ?_ (measureReal_mono (μ:=N) v)
  let a := bottom*exp (-s^2/2)
  have l (z : ℝ) (hz : z ∈ Set.Ioc s (s+1/s)) : a ≤ gaussianPDFReal 0 1 z := by
    have t := pow_le_pow_left₀ (sp.trans hz.1).le hz.2 2
    unfold a bottom
    rw [density,mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ dens0_pos.le
    apply exp_le_exp.mpr
    linarith only [t,pow_le_pow_left₀ ip.le iu 2,show s*(1/s)=1 by field_simp]
  rw [formula]
  refine le_trans ?_ (setIntegral_mono_on
    ((integrableOn_const (μ:=(volume:Measure ℝ)) (s:=Set.Ioc s (s+1/s)) (C:=a)).mpr
      (Or.inr (by rw [Real.volume_Ioc];exact ENNReal.ofReal_lt_top)))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc l)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul]
  unfold a mills;exact le_of_eq (by ring)

theorem mass_wide (sl : 1 ≤ s) (dp : 0 < δ) (du : δ ≤ 1/16) :
    N.real (wide s δ) ≤ mass s + topPad * δ * mills s := by
  have sp := zero_lt_one.trans_le sl
  let d := 8*δ/s
  have ds : d*s = 8*δ := div_mul_cancel₀ _ sp.ne'
  have dn : 0 ≤ d := by unfold d; positivity
  have du' : d ≤ s := (div_le_iff₀ sp).mpr (by nlinarith)
  let c := dens0*exp 1*exp (-s^2/2)
  have r (a : ℝ) (ha : s-d ≤ a) :
      N.real (Set.Ioc a (a+d)) ≤ d*c := by
    have b (z : ℝ) (hz : z ∈ Set.Ioc a (a+d)) : gaussianPDFReal 0 1 z ≤ c := by
      unfold c
      rw [density,mul_assoc,←exp_add]
      apply mul_le_mul_of_nonneg_left _ dens0_pos.le
      apply exp_le_exp.mpr
      have q := pow_le_pow_left₀ (sub_nonneg.mpr du') (ha.trans hz.1.le) 2
      linarith only [q,ds,du,sq_nonneg d]
    refine (interval_price measurableSet_Ioc (by simp) b).trans_eq ?_
    rw [Real.volume_real_Ioc_of_le (by linarith)];ring
  have sub : wide s δ ⊆ band s ∪ (Set.Ioc (s-d) (s-d+d) ∪ Set.Ioc (2*s) (2*s+d)) := by
    intro z hz
    change s-d < z ∧ z ≤ 2*s+d at hz
    rcases le_or_gt z s with a|a
    · exact Or.inr (Or.inl ⟨hz.1,by linarith⟩)
    rcases le_or_gt z (2*s) with b|b
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr (Or.inr ⟨b,hz.2⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans ((add_le_add (r _ le_rfl) (r _ (by linarith))).trans_eq ?_))))
  unfold c d topPad mills;ring

end GaussianPair
end HD44.Six
