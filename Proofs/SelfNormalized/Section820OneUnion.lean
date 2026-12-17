import SelfNormalized.Section820OneSharper
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Drop Section811.Bridge

theorem mark_union [NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    {M₆ a:ℝ} (data:Section811.dataClass6 P M κ U M₆)
    (an:0≤M₆) (ap:0<a) (au:a≤1/2) (L:ℝ) (ru:rate n p≤1):
    (sample P n).real {x|∃j:Fin p, amplify L x∈omittedColumn a j} ≤
      p*price6 n p (L^6*M₆) a:=by
  let e:Fin p→Set (Rows n p):=fun j=>{x|amplify L x∈omittedColumn a j}
  have one (j:Fin p):(sample P n).real (e j) ≤ price6 n p (L^6*M₆) a:=by
    have sw:=scaled_winners P ν data ap au L ru 0 j
    have q:=sw.trans (mul_le_mul_of_nonneg_left (trivial_affine P ν n j)
      (show 0≤price6 n p (L^6*M₆) a by unfold price6;positivity))
    have pr:(((sample P n).prod (sample ν n)).prod (sample ν n)).real
        ((e j ×ˢ (Set.univ:Set (Vec n))) ×ˢ (Set.univ:Set (Vec n))) = (sample P n).real (e j):=by
      simp only [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    rw [mul_one] at q
    rw [←pr]
    refine le_trans ?_ q
    refine measureReal_mono ?_
    exact fun _ h=>⟨h.1.1,sq_nonneg _⟩
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le (μ:=sample P n) e).trans
    ((sum_le_sum (s:=univ) fun j _=>one j).trans ?_)
  simp

theorem drop_conditioned [NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
    {M₆ b₀ b s ρ:ℝ} (data:Section811.dataClass6 P M κ U M₆) (wt:weightClass ν B)
    (an:0≤M₆) (bp:0<b) (bu:b≤1/2) (op:0<b₀) (ou:b₀≤1/2) (ru:rate n p≤1)
    (rp:0<ρ):
    let a:=min b b₀
    let L:=Drop.stretch a B
    (sample P n).real {x|ρ<(sample ν n).real {w|ρ<refitDrop ν b₀ b s (x,w)}} ≤
      p*price6 n p (L^6*M₆) a :=by
  intro a L
  have ap:0<a:=lt_min bp op
  have wb:∀ᵐ w ∂sample ν n,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  refine le_trans ?_ (mark_union P ν data an ap ((min_le_left ..).trans bu) L ru)
  refine measureReal_mono ?_
  intro x hx
  by_contra fail
  have zero:(sample ν n) {w|ρ<refitDrop ν b₀ b s (x,w)}=0:=by
    rw [show {w|ρ<refitDrop ν b₀ b s (x,w)}={w|¬¬ρ<refitDrop ν b₀ b s (x,w)} by simp,←ae_iff]
    filter_upwards [wb] with w hw
    obtain ⟨u,hu⟩:=wt.2.2.exists
    have bn:0≤B:=(abs_nonneg _).trans hu
    have e : Prod.mk (x,w) ⁻¹' refitEvent b₀ b s = ∅:=by
      apply Set.eq_empty_of_subset_empty
      rintro v ⟨j,hj,-⟩
      have k:amplify L x∉omittedColumn a j:=fun m=>fail ⟨j,m⟩
      have both:=Finset.mem_inter.mp (masks ap (min_le_left ..) (min_le_right ..)
        bu ou bn ru x w hw ((mem_keep a (amplify L x) j).mpr k))
      exact hj.elim ((mem_keep ..).mp both.1) ((mem_keep ..).mp both.2)
    change ¬ ρ<refitDrop ν b₀ b s (x,w)
    rw [refitDrop,e,measureReal_empty];exact not_lt.mpr rp.le
  change ρ<(sample ν n).real {w|ρ<refitDrop ν b₀ b s (x,w)} at hx
  rw [Measure.real,zero,ENNReal.toReal_zero] at hx
  exact (not_lt.mpr rp.le) hx

end OrdinaryWildThreeHalves.EvenFit.One
