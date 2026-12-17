import GaussianHolderProfiles

noncomputable section
namespace SelfNormalized.GaussianHolderHeat.BinaryIntervals
open Real Finset Filter MeasureTheory ProbabilityTheory Specification Experiments PopulationAssembly
open scoped BigOperators Topology
variable {p : ℕ} (d : BinaryIntervals p)

/-- Finite-dimensional strip bounds for the full product and its time and
spatial derivatives. No dimension factor carries into the final comparison. -/
theorem strip_bounds {T : Type*} (t : T→ℝ) (g : T→Vec p) {cut : ℝ} (hc : 0<cut) (bound : ∀ y,cut≤t y) :
    bounded (fun y=>d.value (t y) (g y)) ∧ bounded (fun y=>d.time (t y) (g y)) ∧
    (∀j,bounded (fun y=>d.grad j (t y) (g y))) ∧ (∀j,bounded (fun y=>d.curv j (t y) (g y))) := by
  let z := fun y j => d.z (t y) (g y) j
  have s (j : Fin p) := profile_strip_bounds t (fun y=>z y j) (K:=d.K) hc bound (d.order j) (d.outPos j) (d.inPos j)
  have f (j) := (s j).1
  have b (j) := (s j).2.1
  have c (j) := (s j).2.2.1
  have v (j) := (s j).2.2.2
  have valueBound : bounded (fun y=>d.value (t y) (g y)) := (bounded.sum _ f).exp
  have grads (l) := bounded.sum _ (fun j => (b j).mul (bounded.const (d.A j l)))
  have curvs (l) := bounded.sum _ (fun j => (c j).mul (bounded.const ((d.A j l)^2)))
  exact ⟨valueBound,valueBound.mul (bounded.sum _ v),fun l => valueBound.mul (grads l),
     fun l=>valueBound.mul ((grads l).sq.add (curvs l))⟩

/-- The sign needed after Gaussian integration by parts, now for the explicit
profile fields evaluated at the actual scaled observation A g. -/
theorem parabolic (P : RowLaw p) {κ : ℝ} (row : standardRows P) (sp : spectralBounds P κ d.K)
    (fac : ∀i j,(∑ l,d.A i l*d.A j l)=correl P i j) {t : ℝ} (ht : 0<t) (g : Vec p) :
    0 ≤ 2*d.time t g - ∑ j,d.curv j t g := by
  let z := d.z t g
  have hj := d.scalardata t ht
  have h := product_heat_supersolution P d.A row sp fac d.phi t z (d.first t)
      (fun j=>d.second t j (z j)) (fun j=>d.vel t j (z j)) (fun j=>(hj j).1 _) (fun j=>(hj j).2.1)
      (fun j=>(hj j).2.2.1 _) (fun j=>(hj j).2.2.2 _)
  have tm := (HasDerivAt.sum (u:=univ) (fun j _ => (hj j).1 (z j))).exp.deriv
  change deriv (fun u=>product d.phi u z) t = d.time t g at tm
  rw [tm] at h
  simp_rw [column_curvature d.A _ z d.phi t (d.first t) (fun j=>d.second t j (z j))
     (fun j=>(hj j).2.1) (fun j=>(hj j).2.2.1 _)] at h
  exact h

private theorem gaussian_coord_abs (p : ℕ) (j : Fin p) : Integrable (fun g : Vec p => |g j|) (standardArray p) := by
  have sq : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    by_contra hn; have eid := integral_undef hn;linarith [PositiveScalar.normal_moment_24.1]
  have rid := ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq).integrable (by norm_num : (1:ENNReal)≤2)
  have gI : Integrable (fun g : Vec p => g j) (standardArray p) :=
       ((PositiveScalar.eval_preserve (gaussianReal 0 1) j).integrable_comp measurable_id.aestronglyMeasurable).2 rid
  exact gI.abs

/-- Locally in 0<t<1 the differentiated interpolation has an explicit
integrable envelope of the form M₀+∑Mⱼ|gⱼ|, from the preceding strip bounds. -/
theorem local_domination (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0<ε ∧ (∀τ∈Metric.ball t ε,τ∈Set.Ioo (0:ℝ) 1) ∧
    ∃ env : Vec p→ℝ, Integrable env (standardArray p) ∧
         ∀g τ,τ∈Metric.ball t ε → ‖d.change τ g‖ ≤ env g := by
  let ε := min t (1-t)/2
  have hε : 0<ε := by dsimp [ε];exact div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (by norm_num)
  have bounds {τ} (h : τ∈Metric.ball t ε) : t/2≤τ ∧ τ≤(1+t)/2 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    dsimp [ε] at h
    constructor <;> linarith [min_le_left t (1-t),min_le_right t (1-t)]
  refine ⟨ε,hε,(fun τ h=> ⟨by linarith [(bounds h).1,ht.1],by linarith [(bounds h).2,ht.2]⟩),?_⟩
  let E := Metric.ball t ε
  let T := E × Vec p
  let τ := fun y : T => y.1.val
  let g := fun y : T => y.2
  have B := d.strip_bounds τ g (cut:=t/2) (by linarith [ht.1]) (fun y=>(bounds y.1.property).1)
  have ss : bounded (fun y : T => (2*scale (τ y))⁻¹) := by
    apply bounded.inv_of_lower (d:=2*sqrt ((1-t)/2)) (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith [ht.2])))
    intro y;apply mul_le_mul_of_nonneg_left _ (by norm_num);apply sqrt_le_sqrt; linarith [(bounds y.1.property).2]
  obtain ⟨M,M0,hM⟩:=B.2.1
  have gbd (j) := ss.mul (B.2.2.1 j)
  classical choose V V0 hV using gbd
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  refine ⟨fun x=>M+∑j,|x j| * V j,(integrable_const _).add (integrable_finset_sum (s:=univ) (fun j _ => (gaussian_coord_abs p j).mul_const (V j))),?_⟩
  intro x r hr
  let y : T := (⟨r,hr⟩,x)
  have eq : 1/(2*scale r)*(∑ j,x j*d.grad j r x)=∑ j,x j*((2*scale r)⁻¹*d.grad j r x) := by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  unfold change
  rw [Real.norm_eq_abs,eq]
  refine (abs_sub _ _).trans (add_le_add (hM y) ((abs_sum_le_sum_abs _ _).trans ?_))
  exact sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hV j y) (abs_nonneg _))

end SelfNormalized.GaussianHolderHeat.BinaryIntervals
