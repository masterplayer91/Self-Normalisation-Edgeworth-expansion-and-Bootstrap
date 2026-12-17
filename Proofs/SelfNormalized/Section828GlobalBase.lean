import SelfNormalized.Section827PopMixUniform
import SelfNormalized.Section828GaussBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows correl)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}
variable [NeZero p] {T D C H B η V:ℝ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

open SelfNormalized.CubeDensityChart
variable [NeZero n] {κ:ℝ} {x:Rows n p}


/-- Anchored contribution of the two marked terms. -/
def globalMark (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  (∫z,anchored w χ d₀ a z * markJet z x).re

/-- The translated Gaussian term vanishes exactly off the cutoff. -/
theorem gaussValue_vanish (hn:0≤H) (cut:∀v,D<‖v‖ → χ v=0)
    (hf:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (far:D<‖shift d₀ x‖):gaussValue w χ d₀ a x=0:=by
  rw [anchored_shift,(gaussian_trial x hn (anchor_smooth hf x)).2]
  simp [bandTrial,boxProfile,gaussPlane,cut _ far]

/-- A deterministic spectral envelope for the two marked terms.
The phase of the translation does not change its norm. -/
theorem globalMark_point (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dn:0≤D) (ds:D≤1) (sm:(p:ℝ)*D≤κ/2)
    (near:‖scatterEntry (normalizedRows x)-correl P‖≤D) (z:RankPlane p):
    ‖markJet z x‖ ≤ (uniformCost p+1) * freqAmp z^12 *
      exp (-(κ/4)*min (n:ℝ) (firstEnergy z)):=by
  have g:=gauss_decay cor kp dn sm near z
  have f:=uniform_point cor kp dn ds sm near z
  have id:markJet z x=scatterPhase z x*(evenPolynomial 1 x z - gaussCF x z):=by
    unfold markJet evenPolynomial;ring
  rw [id,norm_mul,scatterPhase_sum,Complex.norm_exp_ofReal_mul_I,one_mul]
  have q:=g.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (n:=12) (freqAmp_ge z)))
  exact (norm_sub_le ..).trans ((add_le_add f q).trans_eq (by ring))

theorem globalMark_bound (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dn:0≤D) (ds:D≤1) (sm:(p:ℝ)*D≤κ/2)
    (near:‖scatterEntry (normalizedRows x)-correl P‖≤D)
    {g:RankPlane p→ℂ} (vn:0≤V) (wt:spectralWeight volume (κ/4) m n V g):
    |(∫z,g z*markJet z x).re|≤(uniformCost p+1)*(V*(expCost (κ/4) m+1)):=by
  have mm:Measurable (fun z=>markJet z x):=by
    have id:(fun z=>markJet z x)=(fun z=>scatterPhase z x*(evenPolynomial 1 x z-gaussCF x z)):=by
      funext z;unfold markJet evenPolynomial;ring
    rw [id]
    refine Measurable.mul ?_ ((evenPolynomial_cont 1 x).measurable.sub (gaussCF_cont x).measurable)
    simp_rw [scatterPhase_sum]
    fun_prop
  have bp:=uniformCost_pos p
  have g:=(comb_integral (by positivity) vn (by positivity) wt mm
    (globalMark_point cor kp dn ds sm near)).2
  exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans g)

#print axioms globalMark_bound
#print axioms gaussValue_vanish

end SelfNormalized.TwoRunBounds.Pop
end
