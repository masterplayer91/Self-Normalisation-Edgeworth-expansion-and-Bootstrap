import SelfNormalized.Section820OneMask
import SelfNormalized.Section820OneWinners
import SelfNormalized.Section820OneEvent
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

namespace Drop

theorem marked_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {M₆ a b₀ b s v:ℝ} (data:Section811.dataClass6 P M κ U M₆) (wt:weightClass ν B)
    (ap:0<a) (ab:a≤b) (ao:a≤b₀) (bu:b≤1/2) (ou:b₀≤1/2)
    (ru:rate n p≤1) (dom:∀z:ℝ,s≤z→v≤z^2) :
    (((sample P n).prod (sample ν n)).prod (sample ν n)).real (refitEvent b₀ b s) ≤
       price6 n p ((stretch a B)^6*M₆) a *
       ∑j:Fin p,affine2LeaveTwoTail (tripleLaw P ν) n (fun z=>z.2*(z.1.2*z.1.1 j))
        (fun z=>z.2*z.1.2) Prod.snd v :=by
  let L:=stretch a B
  let μ:=((sample P n).prod (sample ν n)).prod (sample ν n)
  let E(j:Fin p):={z:(Rows n p×Vec n)×Vec n|
    amplify L z.1.1∈omittedColumn a j ∧ v≤(column (resample (resample z.1.1 z.1.2) z.2) j)^2}
  have wb:∀ᵐ w ∂sample ν n,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have bw:∀ᵐ z ∂μ,∀i,|z.1.2 i|≤B:=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae wb)
  have sub:refitEvent b₀ b s ≤ᵐ[μ] (⋃j,E j):=by
    filter_upwards [bw] with z hz
    obtain ⟨w,hw⟩:=wt.2.2.exists
    have bn:0≤B:=(abs_nonneg _).trans hw
    rintro ⟨j,hj,hi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_,dom _ hi⟩
    by_contra k
    have both:=Finset.mem_inter.mp (masks ap ab ao bu ou bn ru z.1.1 z.1.2 hz
      ((mem_keep a (amplify L z.1.1) j).mpr k))
    exact hj.elim ((mem_keep ..).mp both.1) ((mem_keep ..).mp both.2)
  rw [mul_sum]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ((measureReal_iUnion_fintype_le (μ:=μ) E).trans ?_)
  exact sum_le_sum fun j _=>scaled_winners P ν data ap (ab.trans bu) L ru v j

theorem trivial_affine (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (n:ℕ) (j:Fin p):
    affine2LeaveTwoTail (tripleLaw P ν) n (fun z=>z.2*(z.1.2*z.1.1 j))
        (fun z=>z.2*z.1.2) Prod.snd 0 ≤ 1 := by
  unfold affine2LeaveTwoTail
  apply Finset.sup'_le;intro I _
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

end Drop

end OrdinaryWildThreeHalves.EvenFit.One
