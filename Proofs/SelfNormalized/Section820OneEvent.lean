import SelfNormalized.Section820OneAmplify
import SelfNormalized.Section820Proxy
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811.Bridge

def refitEvent (b₀ b s:ℝ):Set ((Rows n p×Vec n)×Vec n):=
  {z|∃j:Fin p, (z.1.1∈omittedColumn b₀ j ∨ resample z.1.1 z.1.2∈omittedColumn b j) ∧
      s≤column (resample (resample z.1.1 z.1.2) z.2) j}

def refitDrop (ν:ProbabilityMeasure ℝ) (b₀ b s:ℝ) (z:Rows n p×Vec n):=
  (sample ν n).real (Prod.mk z ⁻¹' refitEvent b₀ b s)

theorem refit_restore [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ) (b₀:ℝ)
    (x:Rows n p) (w:Vec n) {b s t:ℝ} (bn:0≤b) (tp:0<t) (st:s≤t):
    |leftFit ν (resample x w) t-leftFit ν (screen b (bandProxy b₀ b x w)) t| ≤
      refitDrop ν b₀ b s (x,w):=by
  let y:=resample x w
  let h:=bandProxy b₀ b x w
  let F:Set (Vec n):={v | OrdinaryWildThreeHalves.score (resample y v)<t}
  let R:Set (Vec n):={v | OrdinaryWildThreeHalves.score (resample (screen b h) v)<t}
  have fm:MeasurableSet F:=by
    unfold F;apply measurableSet_lt _ measurable_const
    exact score_measurable.comp (by unfold resample;fun_prop)
  have all (v:Vec n): v∈F ↔ ∀j,column (resample y v) j<t:=by
    simp [F,OrdinaryWildThreeHalves.score,Finset.sup'_lt_iff]
  have eq (v:Vec n) (j:Fin p) (hj:j∈keepColumns b₀ x):
      column (resample h v) j=column (resample y v) j:=by
    unfold column resample h; simp only [proxy_eq b w hj];rfl
  have sub:F⊆R:=by
    intro v a
    refine (screened_event h v tp).mpr ?_
    intro j hj
    rw [eq v j ((proxy_mem bn b₀ x w j).mp hj).1]
    exact (all v).mp a j
  have bad:R\F⊆(Prod.mk (x,w) ⁻¹' refitEvent b₀ b s):=by
    rintro v ⟨r,f⟩
    have ex:=mt (all v).mpr f
    push_neg at ex
    obtain ⟨j,hj⟩:=ex
    refine ⟨j,?_,st.trans hj⟩
    by_contra! e
    have u:=(mem_keep b₀ x j).mpr e.1
    have q:=(proxy_mem bn b₀ x w j).mpr ⟨u,(mem_keep ..).mpr e.2⟩
    exact (not_lt_of_ge hj) ((eq v j u) ▸ ((screened_event h v tp).mp r j q))
  change |(sample ν n).real F-(sample ν n).real R|≤_
  rw [abs_sub_comm,←measureReal_diff sub fm,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono bad

theorem charge_event (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (b₀ b s:ℝ):
    Charge ((sample P n).prod (sample ν n)) (refitDrop ν b₀ b s)
      ((((sample P n).prod (sample ν n)).prod (sample ν n)).real (refitEvent b₀ b s)) := by
  let μ:=(sample P n).prod (sample ν n)
  let ρ:=sample ν n
  let H:=refitEvent (n:=n) (p:=p) b₀ b s
  have hm:MeasurableSet H:=by
    unfold H refitEvent;rw [Set.setOf_exists]
    refine MeasurableSet.iUnion fun j=>MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.union ((omittedColumn_measurable b₀ j).preimage
        (measurable_fst.comp measurable_fst)) ((omittedColumn_measurable b j).preimage
        (show Measurable (fun z:(Rows n p×Vec n)×Vec n=>resample z.1.1 z.1.2) by unfold resample;fun_prop))
    · exact measurableSet_le (measurable_const (a:=s)) (show Measurable (fun z:(Rows n p×Vec n)×Vec n=>column (resample (resample z.1.1 z.1.2) z.2) j) by unfold resample column;fun_prop)
  have gm:Measurable (refitDrop (n:=n) (p:=p) ν b₀ b s):=
    (measurable_measure_prodMk_left (ν:=ρ) hm).ennreal_toReal
  refine ⟨gm,fun _=>measureReal_nonneg,(integrable_const (μ:=μ) (1:ℝ)).mono' gm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤refitDrop ν b₀ b s x from measureReal_nonneg)]
      exact measureReal_le_one),?_⟩
  apply le_of_eq
  unfold refitDrop Measure.real
  rw [Measure.prod_apply hm,integral_toReal (measurable_measure_prodMk_left (ν:=ρ) hm).aemeasurable
      (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]

end OrdinaryWildThreeHalves.EvenFit.One
