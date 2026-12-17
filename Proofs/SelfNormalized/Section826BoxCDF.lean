import SelfNormalized.Section826BoxBound
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)
variable [NeZero p] {b ρ M η T D C U c L S : ℝ}

def predictionBox (n:ℕ) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (ψ:ScatterSpace p→NumSpace p) (ν:ProbabilityMeasure ℝ) (x:Rows n p):ℝ:=
  prediction volume (scatterWeight 4 n (boxProfile w χ ψ)) ν x

/-- No hypothesis on the leading terms of either prediction is needed
to sandwich the actual fitted rank distribution. -/
theorem prediction_sandwich [NeZero n] {x : Rows n p} {ν : ProbabilityMeasure ℝ}
    {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} (q:KernelLaw n T w K) (tn:0≤T)
    (sn:0≤S) (dp:0<D) (size:∑ i, normalizedSize x i^2 ≤ S)
    (reg:thirdRegular c C U (4 * firstOrder p k) x)
    (wt : ∀ f : RankPlane p → ℂ, SmoothBand 4 k n H f →
      spectralWeight volume c (4 * firstOrder p k) n U (scatterWeight 4 n f))
    (law:ν=runOneLaw ∨ ν=runTwoLaw) (bp:0<b) (bu:b<1)
    (χ:ScatterSpace p→ℝ) (ψ:ScatterSpace p→NumSpace p)
    (clip:∀t,χ t∈Icc (0:ℝ) 1)
    (hit:∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ ψ t=exactWidth x b t)
    (lo:SmoothBand 4 k n H (boxProfile w χ (inset n ψ)))
    (hi:SmoothBand 4 k n H (boxProfile w χ (outset n ψ))):
    let e:=(T+C+scatterCost p S D)*sixthWidth x
    predictionBox n w χ (inset n ψ) ν x-e ≤ fittedRankCDF ν x b ∧
    fittedRankCDF ν x b ≤ predictionBox n w χ (outset n ψ) ν x+e:=by
  intro e
  let l:=predictionBox n w χ (inset n ψ) ν x
  let u:=predictionBox n w χ (outset n ψ) ν x
  let v:=(u+l)/2
  let B:=((u-l)/2)/sixthWidth x
  have eq:B*sixthWidth x=(u-l)/2:=div_mul_cancel₀ _ (sixthWidth_pos x).ne'
  have fit:BoxTerms w k H D B x ν b v:=by
    refine ⟨χ,ψ,clip,hit,lo,hi,?_,?_⟩
    · change v-B*sixthWidth x ≤ l
      rw [eq];unfold v; linarith
    change u ≤ v+B*sixthWidth x
    rw [eq];unfold v; linarith
  have t:=abs_le.mp (approx_profile_cdf sn dp zero_le_one tn size reg wt law bp bu
    (box_to_profile q tn fit))
  change l-e ≤ _ ∧ _ ≤ u+e
  have z:(B+T+C+1*scatterCost p S D)*sixthWidth x=(u-l)/2+e:=by
    rw [←eq];unfold e;ring
  rw [z] at t
  unfold v at t
  constructor<;>linarith only [t.1,t.2]

#print axioms prediction_sandwich

end SelfNormalized.TwoRunBounds
end
