import SelfNormalized.Section829Signed
import SelfNormalized.Section829Pair
import SelfNormalized.Section829MarkReplace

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

variable {h:Rows n p→ℝ} {C:ℝ}
def signedBill (p:ℕ) (L F:ℝ):ℝ:=
  1+boxPrice p L*(2*F^2+1)+boxPrice p (L+1)
theorem signedBill_one (p:ℕ) (ln:0≤L) (F:ℝ):1≤signedBill p L F:=by
  have:=boxPrice_pos p ln
  have g:=boxPrice_pos p (by positivity:0≤L+1)
  unfold signedBill;exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) g.le

variable (l:AtLevel w χ d₀ η L F a H h)
include l
omit [NeZero p] in
theorem AtLevel.full_bound (hs:|s|≤1/(n:ℝ)^2) (z:NumSpace p) (x:Rows n p):
    ‖signedMode w χ d₀ a h s z x‖≤signedBill p L F*freqWindow z*sixthWidth x:=by
  have ln:=zero_le_one.trans l.pos
  have bp:=boxPrice_pos p ln
  have cp:=boxPrice_pos p (by positivity:0≤L+1)
  have wp:=sixthWidth_pos x
  have wn:=window_nn z
  have d:0≤1/(n:ℝ)^2:=by positivity
  have we:1/(n:ℝ)^2≤sixthWidth x:=le_add_of_nonneg_right (by positivity)
  have hh:h x^2≤F^2*sixthWidth x:=by
    have u:=pow_le_pow_left₀ (abs_nonneg _) (l.size x) 2
    rwa [sq_abs,mul_pow,sq_sqrt wp.le] at u
  have sh:h x^2+1/(n:ℝ)* |h x|≤(2*F^2+1)*sixthWidth x:=by
    have m:=sq_nonneg (1/(n:ℝ)-|h x|)
    rw [sub_sq,sq_abs,div_pow,one_pow] at m
    linarith only [hh,m,we,d,sq_nonneg (h x)]
  have err:=(l.base_error z x).trans (mul_le_mul_of_nonneg_left sh (by positivity))
  have pair:=l.pair (r:=1/(n:ℝ)^2) (f:=moved a h) (g:=moved a h)
    x z (l.center x) (l.center x) hs (by rw [abs_zero];exact d) d
    (by rw [sub_self,abs_zero];exact d) (by rwa [sub_zero])
  have more:=pair.trans (mul_le_mul_of_nonneg_left we (mul_nonneg cp.le wn))
  have eq:signedMode w χ d₀ a h s z x=
      signedMode w χ d₀ a h 0 z x +
      (shiftedMode w χ d₀ (moved a h) s z x-shiftedMode w χ d₀ (moved a h) 0 z x):=by
    simp only [signedMode,Pi.sub_apply];ring
  rw [eq]
  refine (norm_add_le ..).trans ((add_le_add err more).trans ?_)
  unfold signedBill
  linarith only [mul_nonneg wn wp.le]

omit [NeZero p] in
theorem AtLevel.centered (an:AnalysisBound P n 22 C) (q:KernelLaw n T w K) (hn:0≤H)
    (hs:|s|≤1/(n:ℝ)^2):
    let v:=recover (shiftedMode w χ d₀ (moved a h) s)
    let e:=fun x=>v x-faceTrial w χ d₀ a x+h x*trialDerivative w χ d₀ a x
    Integrable e (sample P n) ∧ |∫x,e x ∂sample P n|≤C*logWeight n/(n:ℝ)^2*signedBill p L F:=by
  have b:1/(n:ℝ)^2≤signedBill p L F:=by
    refine le_trans ?_ (signedBill_one p (zero_le_one.trans l.pos) _)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    rw [div_le_iff₀ (by positivity)];nlinarith [l.nn]
  have h₀:=an (plain n p) _ (Or.inl rfl) (l.control hs) _ b (fun z x=>by
    rw [plain,abs_one,one_mul];exact l.full_bound hs z x)
  simp only [plain,one_mul,l.recover_signed hs q hn] at h₀
  exact h₀

theorem AtLevel.signed_estimate (an:AnalysisBound P n 22 C) (q:KernelLaw n T w K) (hn:0≤H)
    (dn:∀x,0≤trialDerivative w χ d₀ a x) (hs:|s|≤1/(n:ℝ)^2):
    let v:=recover (shiftedMode w χ d₀ (moved a h) s)
    Integrable (profileCost w χ d₀ a v) (sample P n) ∧
    |∫x,profileCost w χ d₀ a v x ∂sample P n|≤
      C*logWeight n/(n:ℝ)^2*signedBill p L F+F*(C*logWeight n/(n:ℝ)^2*boxSum p L):=by
  have gm:Measurable (globalMark w χ d₀ a):=by
    apply globalMark_meas
    simp only [anchored,jetBand,add_zero,translate]
    have em:=measurable_scatterWeight (l.smooth _ l.current).1 4 n
    apply em.mul
    unfold planePair;fun_prop
  have dm:=trialDerivative_meas hn (l.smooth _ l.current) (l.smooth _ l.next)
  obtain ⟨wi,wb⟩:=l.gradient_mean an q hn
  obtain ⟨fi,fb⟩:=l.centered an q hn hs
  exact replace_mark l.fp l.approx dn dm l.cm gm wi ((le_abs_self _).trans wb) fi fb

#print axioms AtLevel.signed_estimate

end SelfNormalized.TwoRunBounds.Pop
end
