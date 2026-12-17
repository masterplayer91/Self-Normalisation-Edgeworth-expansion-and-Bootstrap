import SelfNormalized.Section820TwoPass
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem conditional_cost {Ω Ξ:Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ:Measure Ω} [IsProbabilityMeasure μ] {ξ:Measure Ξ} [IsProbabilityMeasure ξ]
    {f:Ω×Ξ→ℝ} {r:ℝ} (h:Charge (μ.prod ξ) f r):
    ∃V:Ω→ℝ,Charge μ V r ∧ ∀x:Ω,∀d:ℝ,0<d → d≤1 →
      ξ.real {w|d≤f (x,w)}≤V x/d:=by
  let g:Ω×Ξ→ℝ:=fun z=>min (f z) 1
  have nn:∀z,0≤g z:=fun z=>le_min (h.nn _) zero_le_one
  have gm:Measurable g:=h.meas.min measurable_const
  have gi:Integrable g (μ.prod ξ):=h.int.mono' gm.aestronglyMeasurable (Eventually.of_forall
    fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (nn _)];exact min_le_left ..)
  let V:=fun x=>∫ w,g (x,w) ∂ξ
  have m:Measurable V:=gm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨V,⟨m,fun x=>integral_nonneg fun _=>nn _,gi.integral_prod_left,?_⟩,?_⟩
  · rw [←integral_prod g gi]
    exact (integral_mono gi h.int (fun _=>min_le_left ..)).trans h.est
  intro x d dp du
  have y:Charge ξ (fun w=>g (x,w)) (V x):=by
    have b:Measurable (fun w=>g (x,w)):=gm.comp (measurable_const.prodMk measurable_id)
    refine ⟨b,fun _=>nn _,(integrable_const (1:ℝ)).mono' b.aestronglyMeasurable ?_,le_rfl⟩
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    exact min_le_right ..
  exact le_trans (measureReal_mono (fun w hw=>le_min hw du)) (y.large dp)

def lowerPass [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b₀ b s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|inside s L x ∧ inside s L (resample x w) ∧ rankGap P A b₀ b x w < -d}
def upperPass [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b₀ b s L d:ℝ) (x:Rows n p):Set (Vec n):=
  {w|(inside s L x ∧ inside s L (resample x w)) → rankGap P A b₀ b x w ≤ d}

theorem two_rank_interval [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (b₀ b s L:ℝ) (x:Rows n p)
    (W:Vec n→ℝ) (d V:ℝ)
    (tail:(sample ν n).real {w|d≤W w}≤V)
    (ok:∀w,inside s L x → inside s L (resample x w) →
     |(refittedRank ν x w-outerRank ν x)-rankGap P A b₀ b x w|≤W w):
    (sample ν n).real (lowerPass P A b₀ b s L d x)-V ≤ strictSecondRank ν x ∧
    weakSecondRank ν x ≤ (sample ν n).real (upperPass P A b₀ b s L d x)+V:=by
  let E:={w|d≤W w}
  let F:={w|refittedRank ν x w<outerRank ν x}
  let G:={w|refittedRank ν x w≤outerRank ν x}
  have i:lowerPass P A b₀ b s L d x ⊆ F∪E:=by
    rintro w ⟨u,v,h⟩
    by_cases e:d≤W w
    · exact Or.inr e
    exact Or.inl (show refittedRank ν x w<outerRank ν x by
      linarith only [(abs_le.mp (ok w u v)).2,h,e])
  have j:G⊆upperPass P A b₀ b s L d x∪E:=by
    intro w hw
    by_cases e:d≤W w
    · exact Or.inr e
    left
    rintro ⟨u,v⟩
    change refittedRank ν x w≤outerRank ν x at hw
    linarith only [(abs_le.mp (ok w u v)).1,hw,e]
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono i).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl tail))),
    (measureReal_mono j).trans ((measureReal_union_le ..).trans (add_le_add le_rfl tail))⟩

end OrdinaryWildThreeHalves.EvenFit.One
