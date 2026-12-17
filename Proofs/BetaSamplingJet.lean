import FixedJetIdentity
namespace SelfNormalized.BetaSamplingJet
open MeasureTheory ProbabilityTheory Set Filter Real Finset Specification PositiveScalar BetaPopulation Polynomial
open scoped Topology
noncomputable section
def jet (p s:ℕ) (B:Set (Vec p)):Polynomial ℝ:=
 C (gaussianBoundary gaussianIdentity B 0)+∑ k∈range (s-1),monomial (k+1) (signedCoefficient (row p) gaussianIdentity B s (k+1))
def h (n:ℕ):ℝ:=(sqrt n)⁻¹
theorem eval_jet (p s n:ℕ) (B:Set (Vec p)):
 (jet p s B).eval (h n)=expansion (row p) gaussianIdentity B s n:=by
 simp [jet,expansion,h,Polynomial.eval_finset_sum,mul_comm]
theorem coeff_jet {p s j:ℕ} (B:Set (Vec p)) (jp:0<j) (js:j<s):
 (jet p s B).coeff j=signedCoefficient (row p) gaussianIdentity B s j:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
 simp [jet,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,show k<s-1 by omega]
theorem small:Tendsto h atTop (𝓝 0):=by
 unfold h; simp_rw [sqrt_eq_rpow];exact ((tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
theorem pos:∀ᶠ n in atTop,0<h n:=by filter_upwards [eventually_gt_atTop 0] with n hn;unfold h;positivity

theorem approx {p s:ℕ} (sp:2≤s) (pp:0<p) (B:Set (Vec p)) (rect:isRectangle B):
 ∃ C:ℝ,∀ᶠ n in atTop, |rectangleMass (row p) n B-(jet p s B).eval (h n)| ≤ C*(h n)^s:=by
 obtain ⟨D,dp,bd⟩:=BetaRemainder.actual s sp
 let a:=signedCoefficient (row p) gaussianIdentity B (s+1) s
 let L:=(ell p)^(3/2:ℝ)
 refine ⟨|a|+D*L^(s+1),?_⟩
 filter_upwards [eventually_gt_atTop 0,small.eventually_lt_const (by norm_num:(0:ℝ)<1),pos] with n np hn h0
 have e:=bd n p np pp B rect
 rw [←eval_jet] at e
 change |(rectangleMass (row p) n B-_)-(h n)^s*a|≤_ at e
 have scale:wScale n p=L*h n:=by unfold wScale L h;rw [div_eq_mul_inv]
 rw [scale,mul_pow,pow_succ (h n)] at e
 have tri:=abs_sub_le (rectangleMass (row p) n B-(jet p s B).eval (h n)) ((h n)^s*a) 0
 simp only [sub_zero,abs_mul,abs_of_nonneg (pow_nonneg h0.le s)] at tri
 have l:0≤L:=rpow_nonneg (by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast pp)]) _
 nlinarith only [e,tri,mul_nonneg (mul_nonneg (mul_nonneg dp.le (pow_nonneg l (s+1))) (pow_nonneg h0.le s)) (sub_nonneg.mpr hn.le)]
end
end SelfNormalized.BetaSamplingJet
#print axioms SelfNormalized.BetaSamplingJet.approx
