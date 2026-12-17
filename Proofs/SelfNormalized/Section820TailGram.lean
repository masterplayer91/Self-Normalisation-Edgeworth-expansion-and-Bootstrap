import SelfNormalized.Section820TailLower
import SelfNormalized.Section820TailScale
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

/-- Uniform in the coordinate and both real shifts. Only the nonnegative
terms indexed by bounded original observations are required. -/
theorem gram_lower (wt:weightClass ν B) (mn:0≤M) :
    ∃K c C:ℝ,0<K ∧ 0<c ∧ 0<C ∧
    ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → rate n p ≤ 1 →
    ∃E:Set (Rows n p × Vec n), MeasurableSet E ∧
      ((sample P n).prod (sample ν n)).real Eᶜ ≤ C*(logSize n p^3/n)^2 ∧
      ∀z∈E, ∀(j:Fin p) (a d:ℝ),
      c*n*(1+a^2+d^2) ≤ ∑i∈univ.filter (fun i=>|z.1 i j|≤K), (z.2 i*z.1 i j-a*z.2 i-d)^2 := by
  let K:=1+|B|+16*M
  have ko:1≤K:=by unfold K;linarith only [abs_nonneg B,mn]
  have kp:=zero_lt_one.trans_le ko
  have bk:B≤K:=by unfold K;linarith only [le_abs_self B,mn]
  have loss:M/K^2≤1/16:=by
    rw [div_le_iff₀ (by positivity)]
    have m:16*M≤K:=by unfold K;linarith only [abs_nonneg B]
    exact (show ∀x r:ℝ, 16*x≤r → 1≤r → x≤1/16*r^2 from by
      intro x r p o; nlinarith only [p,o,sq_nonneg (r-1)]) M K m ko
  refine ⟨K,1/2,18+tailGramCost K^2,kp,by norm_num,by positivity,?_⟩
  intro n p _ _ P data _
  let E:Set (Rows n p × Vec n):=tailRows ⁻¹' (tailBad P ν K n)ᶜ
  have mp:=tail_preserving P ν n
  refine ⟨E,mp.measurable ((tailBad_meas P ν K n).compl),?_,?_⟩
  · have eq:Eᶜ=tailRows ⁻¹' tailBad P ν K n:=by simp [E]
    rw [eq]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le _)).trans
      (tail_gram_rate P ν ko)
  · intro z hz j a d
    exact tailGram_off wt data ko bk loss (tailRows z) hz j a d


end OrdinaryWildThreeHalves.EvenFit.One
end
