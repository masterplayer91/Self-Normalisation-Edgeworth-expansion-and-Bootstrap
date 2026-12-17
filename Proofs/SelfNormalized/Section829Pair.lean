import SelfNormalized.Section829Levels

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

def gapMode (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (v:Rows n p→ℝ) (r:ℝ):Mode n p:=
  shiftedMode w χ d₀ (fun x=>v x+r) (1/(n:ℝ)^2) -
  shiftedMode w χ d₀ (fun x=>v x+(-(2*r))) (-(1/(n:ℝ)^2))

variable (l:AtLevel w χ d₀ η L F a H h)
include l
omit [NeZero n] [NeZero p] in
theorem AtLevel.interval (rs:1/(n:ℝ)^2≤r) (re:r≤η/8):
    BandMode (gapMode w χ d₀ (moved a h) r) 22 ∧
    (∀x z,‖gapMode w χ d₀ (moved a h) r z x‖≤
      (3*boxSum p L)*freqWindow z*r) ∧
    (∀T K, KernelLaw n T w K → recover (gapMode w χ d₀ (moved a h) r)=
      movingGap w χ d₀ (moved a h) r):=by
  have d:0≤1/(n:ℝ)^2:=by positivity
  have rn:=d.trans rs
  have rp:|r|≤η/4:=by rw [abs_of_nonneg rn];linarith
  have np:|-(2*r)|≤η/4:=by rw [abs_neg,abs_of_nonneg (by positivity)];linarith
  have dp:=le_of_eq (abs_of_nonneg d)
  have dn:|-(1/(n:ℝ)^2)|≤1/(n:ℝ)^2:=by rw [abs_neg];exact dp
  have u:=l.change rp dp
  have v:=l.change np dn
  refine ⟨(u.sub v l.nn).increase (by linarith [l.nn]) (by decide),?_,?_⟩
  · intro x z
    have q:=l.pair (r:=3*r)
        (f:=fun y=>moved a h y+r) (g:=fun y=>moved a h y+-(2*r))
        x z (l.admissible x rp) (l.admissible x np) dp dn (by positivity)
        (by dsimp only;rw [abs_le];constructor <;>linarith only [rn])
        (by rw [abs_le];constructor <;>linarith)
    have le:boxPrice p (L+1)≤boxSum p L:=by
      unfold boxSum;exact le_add_of_nonneg_left (by have:=boxPrice_pos p (zero_le_one.trans l.pos);positivity)
    exact q.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le (window_nn z)) (by positivity:0≤3*r)).trans_eq (by ring))
  intro T K q
  funext x
  rw [gapMode,recover_sub u v,recover_outside q,recover_inside q]
  unfold outside inside movingGap
  simp only [sub_eq_add_neg]

omit [NeZero p] in
theorem AtLevel.gradient_mean (an:AnalysisBound P n 22 C)
    (q:KernelLaw n T w K) (hn:0≤H):
    Integrable (fun x=>sixthWidth x*trialDerivative w χ d₀ a x) (sample P n) ∧
    |∫x,sixthWidth x*trialDerivative w χ d₀ a x ∂sample P n|≤
       C*logWeight n/(n:ℝ)^2*boxSum p L:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have b:1/(n:ℝ)^2≤boxSum p L:=by
    refine le_trans ?_ (boxSum_one p (zero_le_one.trans l.pos))
    rw [div_le_iff₀ (by positivity)];nlinarith [l.nn]
  rw [←l.gradient_eq q hn]
  apply an _ _ (Or.inr rfl) (l.gradient.increase (by linarith [l.nn]) (by decide)) _ b
  intro z x
  have t:0<1/(n:ℝ):=by positivity
  have d:|(0:ℝ)|≤1/(n:ℝ)^2:=by rw [abs_zero];positivity
  have pair:=l.pair (r:=1/n) (f:=fun _=>a+1/(n:ℝ)) (g:=fun _=>a)
    x z l.next l.current d d t.le (by rw [show a+1/(n:ℝ)-a=1/n by ring,abs_of_pos t])
    (by simp [t.le])
  have u:boxPrice p (L+1)≤boxSum p L:=
    le_add_of_nonneg_left (by have:=boxPrice_pos p (zero_le_one.trans l.pos);positivity)
  rw [abs_of_pos (sixthWidth_pos _),gradientMode,times,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos np]
  have v:=(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u (window_nn z)) t.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair.trans v) np.le)
    (sixthWidth_pos x).le).trans_eq ?_
  field_simp <;> ring

#print axioms AtLevel.interval
#print axioms AtLevel.gradient_mean

end SelfNormalized.TwoRunBounds.Pop
end
