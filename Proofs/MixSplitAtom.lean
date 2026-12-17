import MixSplitRefresh
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n m i : ℕ} {L : ℝ}
open scoped Classical

def join (P : RowLaw p) (L : ℝ) (i n m : ℕ) (z : Rows n p × Rows m p) :=
  offset P L i m z.1 + inject n (Smooth.block (boundedLaw P L) n z.2)

theorem join_meas (P : RowLaw p) (L : ℝ) (i n m : ℕ) :
    Measurable (join P L i n m) :=
  ((offset_meas P L i m n).comp measurable_fst).add
    ((inject_meas n).comp ((Smooth.block_m _ _ _).comp measurable_snd))

theorem fresh_uncut (P : RowLaw p) (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (ht : L ≤ √(n:ℝ)) (m : ℕ) :
    ∀ᵐ y ∂goodRows P L m, ∀ j : Fin m, cutVec (√(n:ℝ)) (y j) = y j := by
  have w := keepWeight_facts P L prob
  letI : IsProbabilityMeasure (boundedLaw P L) := w.2.2.2.1
  have he : ∀ᵐ x ∂boundedLaw P L, cutVec (√(n:ℝ)) x = x := by
    apply (ae_withDensity_iff w.1.ennreal_ofReal).mpr
    refine ae_of_all _ fun x hx => (cut_on_component P ht x ?_).2
    intro eq
    simp [eq] at hx
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin m => boundedLaw P L) (i:=j)).eventually he

theorem join_decompose (P : RowLaw p) (L : ℝ) (n : ℕ) (y : Rows m p)
    (hc : ∀ j, cutVec (√(n:ℝ)) (y j) = y j) :
    (∑ k, (dataStep n (y k) - offsetPart P L n)) =
    inject n (Smooth.block (boundedLaw P L) n y) := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_sum,sum_apply,Prod.fst_sub,Pi.sub_apply,dataStep,hc,offsetPart,
      Pi.smul_apply,smul_eq_mul,inject,Smooth.block,Smooth.centered,Smooth.lift,Fin.append_left,mul_sub]
  · funext j
    simp only [Prod.snd_sum,sum_apply,Prod.snd_sub,Pi.sub_apply,dataStep,hc,offsetPart,
      Pi.smul_apply,smul_eq_mul,inject,Smooth.block,Smooth.centered,Smooth.lift,Fin.append_right]
    rw [mul_sum]
    apply sum_congr rfl; intro k _
    ring

theorem refresh_part (P : RowLaw p) (L : ℝ) (i : ℕ) (T : Finset (Fin n))
    (h : m ≤ (active i T).card) (e : Fin m ≃ pick i m T) (x : Rows n p)
    (hx : x ∈ cell L T) (y : Rows m p) (hy : ∀ j, cutVec (√(n:ℝ)) (y j) = y j) :
    samplePart i (refresh e (x,y)) = join P L i n m (x,y) := by
  let S := pick i m T
  let F := fun j : Fin n => if j.val < i then
    if j ∈ S then offsetPart P L n else dataStep n (x j) else 0
  let D := fun j : Fin n => dataStep n (refresh e (x,y) j) - offsetPart P L n
  have off : offset P L i m x = ∑ j, F j := by
    unfold offset; rw [(mem_cell _ _ _).mp hx]
  have eq (j : Fin n) : (if j.val < i then dataStep n (refresh e (x,y) j) else 0) =
      F j + (if j ∈ S then D j else 0) := by
    by_cases b : j ∈ S
    · have l : j.val < i := (mem_filter.mp ((pick_ok h).1 b)).2
      simp only [F,b,l,if_true,D]
      abel
    unfold F
    simp only [if_neg b,add_zero]
    rw [show refresh e (x,y) j = x j by unfold refresh; rw [dif_neg b]]
  have eq' (k : Fin m) : D (e k) = dataStep n (y k) - offsetPart P L n := by
    unfold D refresh
    rw [dif_pos (e k).property]
    simp
  change samplePart i (refresh e (x,y)) = offset P L i m x + _
  rw [samplePart,off]
  simp_rw [eq]
  rw [sum_add_distrib]; apply congrArg ((∑ j, F j) + ·)
  rw [← sum_filter,show univ.filter (fun j => j ∈ S) = S by ext; simp,
    sum_subtype S (fun j => Iff.rfl),← e.sum_comp (fun j : S => D j)]
  simp_rw [eq']
  rw [join_decompose P L n y hy]

theorem atom_law (P : RowLaw p) (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (ht : L ≤ √(n:ℝ)) (T : Finset (Fin n)) (h : m ≤ (active i T).card) :
    MeasurePreserving (join P L i n m)
      (((rawSample P n).restrict (cell L T)).prod (goodRows P L m))
      (((rawSample P n).restrict (cell L T)).map (samplePart i)) := by
  let e : Fin m ≃ pick i m T := (Fintype.equivFinOfCardEq (by simp [(pick_ok h).2])).symm
  have sub : pick i m T ⊆ T := (pick_ok h).1.trans (filter_subset _ _)
  have law := refresh_law P prob sub e
  let μ := (rawSample P n).restrict (cell L T)
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L prob).2.2.2.1
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  have eq : join P L i n m =ᵐ[μ.prod (goodRows P L m)] (samplePart i ∘ refresh e) := by
    have hx : ∀ᵐ x ∂μ, x ∈ cell L T := ae_restrict_mem (cell_meas _ _ _)
    filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hx,
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (fresh_uncut P prob ht m)]
      with z a b
    exact (refresh_part P L i T h e z.1 a z.2 b).symm
  refine ⟨join_meas _ _ _ _ _,?_⟩
  rw [Measure.map_congr eq,← Measure.map_map (sample_meas n i) (refresh_meas e),law.map_eq]

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.atom_law
