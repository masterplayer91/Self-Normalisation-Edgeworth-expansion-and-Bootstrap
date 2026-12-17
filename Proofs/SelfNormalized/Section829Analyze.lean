import SelfNormalized.Section829Weights
import SelfNormalized.Section829Splice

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

def logWeight (n:ℕ):ℝ:=(1+log (n:ℝ))^2
theorem logWeight_one (n:ℕ) [NeZero n]:1≤logWeight n:=
  one_le_pow₀ (le_add_of_nonneg_right (log_natCast_nonneg n))

/-- A single inversion estimate for moving thresholds, including both the
unweighted and the weighted characteristic function. -/
def AnalysisBound (P:RowLaw p) (n i:ℕ) (C:ℝ):Prop:=
  ∀(u:Rows n p→ℝ)(g:Mode n p),Allowed u → BandMode g i →
    ∀B:ℝ,1/(n:ℝ)^2≤B →
    (∀z x,|u x| * ‖g z x‖ ≤ B*freqWindow z*sixthWidth x) →
    Integrable (fun x=>u x*recover g x) (sample P n) ∧
    |∫x,u x*recover g x ∂sample P n|≤C*logWeight n/(n:ℝ)^2*B

omit [NeZero n] in
theorem mode_analysis (P:RowLaw p) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (i:ℕ):
    ∃C N:ℝ,0<C ∧ 0<N ∧ ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 →
      AnalysisBound P n i C:=by
  obtain ⟨D,dp,high⟩:=mode_high P hm gap bp ru i
  let c:=cutoffSlope p i b ρ
  have cn:0≤c:=by have:=damping_pos bp ru;unfold c cutoffSlope;positivity
  have fn:=freqVolume_nn p
  have cp:=logBoxCost_pos p
  let C:=(1+p*|M|)*logBoxCost p*(2*(1+c))^2+D*freqVolume p
  let N:=1+liftStart p ^ 2+((2*c)^2)^2
  refine ⟨C,N,by unfold C;positivity,by unfold N;positivity,?_⟩
  intro n inst large u g hu hg B bl cost
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have bn:0≤B:=le_trans (by positivity) bl
  have ns:liftStart p≤n:=le_of_sq_le_sq (by unfold N at large;linarith [sq_nonneg ((2*c)^2)]) np.le
  have cs:(2*c)^2≤(n:ℝ):=le_of_sq_le_sq (by unfold N at large;linarith [sq_nonneg (liftStart p)]) np.le
  obtain ⟨um,ui⟩:=hu.data hm
  obtain ⟨int,j,eq⟩:=hg.swap um ui
  refine ⟨int,?_⟩
  rw [eq]
  have cut(z:NumSpace p)(hz:(n:ℝ)^4<‖z‖):meanMode P u g z=0:=by
    simp [meanMode,hg.stop z hz]
  have bound:=freq_splice j (by positivity:0≤B*(1+p*|M|)/(n:ℝ)^2) cn dp.le cs
    (mode_low hm bn u g cost) (high n ns u g hu hg) cut
  refine (Complex.abs_re_le_norm _).trans (bound.trans ?_)
  have l:1/(n:ℝ)^2≤logWeight n*B:=bl.trans (le_mul_of_one_le_left bn (logWeight_one n))
  have a:=mul_le_mul_of_nonneg_left l
    (by positivity:0≤D*freqVolume p/(n:ℝ)^2)
  unfold C
  rw [show (1+log (n:ℝ))^2=logWeight n from rfl]
  convert add_le_add (le_refl (B*(1+p*|M|)/(n:ℝ)^2*
      (logBoxCost p*((2*(1+c))^2*logWeight n)))) a using 1 <;>ring

#print axioms mode_analysis

end SelfNormalized.TwoRunBounds.Pop
end
