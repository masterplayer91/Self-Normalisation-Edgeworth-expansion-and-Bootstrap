import PopulationClipping
import CurveFinal

noncomputable section
namespace SelfNormalized.PopulationTheorems
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample ExitSectors FaceDeletion DeletionGeometry PopulationClipping
open scoped BigOperators Topology

theorem cap_of_model {z:Bool} {s:ℕ} {q M κ K bC ρ:ℝ} (ss:2≤s)(q3:3≤q)(zq:z=true→q≤4)
    (m0:0≤M) (Kp:0<K) (bc:0<bC) (r0:0≤ρ) (r1:ρ<1):RootToCap z s q M κ K bC ρ := by
  let ρ':=(ρ+1)/2
  have sep:ρ<ρ':=by dsimp [ρ'];linarith
  have up:ρ'<1:=by dsimp [ρ'];linarith
  have H0:0≤classHeight M:=by unfold classHeight;positivity
  obtain ⟨C,cn,ev⟩:=PhysicalTail.retained_smooth_cap (M:=M) (J:=8*K) q3 m0 H0 bc r0 sep up (by positivity) s ss
  have nLarge:=ProjectedSandwich.uniform_sample_threshold (q:=q) (by linarith) (eventually_ge_atTop (2:ℝ))
  refine ⟨C,cn,?_⟩
  filter_upwards [ev,nLarge,eventually_ge_atTop (1:ℝ)] with D result n2 d1
  intro p n P A hn hp eps std mom sp fac gap mode I ord ib ret
  obtain ⟨sg,str,k,t,ht,me,rep,stable,total⟩:=retained_faces P A hp Kp std sp fac ord (sqrt_nonneg _) ib ret
  have el:1≤ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have bp:0≤tailScale n p q:=by unfold tailScale;positivity
  have a0:=RetainedJoin.a_nonneg (z:=z) (s:=s) (show 0≤wScale n p by dsimp [wScale];positivity)
  have tail:tailScale n p q≤exp (1-D):=eps ▸ le_add_of_nonneg_right a0
  have cubic:z=false→(wScale n p)^s≤exp (1-D):=by intro h;subst z;exact eps ▸ le_add_of_nonneg_left bp
  have widths(i):(0≤t i ∧ t i≤classHeight M*sqrt (ell p+D)):=by rw [←height_formula hp d1];exact ht i
  have accept (strict keep:Bool) (t x:ℝ):x∈pred strict keep t ↔ PhysicalTail.accept (!strict) keep t x := by
    cases strict <;>cases keep <;> rfl
  have re(v:Vec p): v∈box I ↔ ∀i,PhysicalTail.accept (!(str i)) (k i) (t i) (signed (sg i) (v i.1)):=by
    simp only [←accept];exact rep v
  have nEnough : 2≤n:=by exact_mod_cast n2 hn hp tail
  have c:=result P z nEnough hp mom std gap (fun zz=>⟨zq zz,mode zz⟩) tail cubic I Prod.fst sg (fun i=> !(str i)) k t widths re total
  apply c.trans (mul_le_mul_of_nonneg_left _ cn)
  rw [eps,←exp_nat_mul];apply exp_le_exp.mpr;norm_num;linarith

/-- Population sampling reconstruction without additional probability estimates
beyond standardized iid rows, polynomial moments, spectral bounds and the projected Cramér condition. -/
theorem sampling {z:Bool} {s:ℕ} {q M κ K bC ρ:ℝ} (ss:2≤s)(q3:3≤q)(zq:z=true→q≤4)
    (m0:0≤M)(kp:0<κ)(Kp:0<K)(bc:0<bC)(r0:0≤ρ)(r1:ρ<1):RetainedJoin.Sampling z s q M κ K bC ρ :=
  all_but_curvature ss q3 zq m0 kp Kp bc r0 r1 (cap_of_model ss q3 zq m0 Kp bc r0 r1)

/-- Theorem 2.5, expressed with the manuscript's literal target and coefficients, all n,p≥1. -/
theorem theorem_2_5 (s:ℕ) (ss:2≤s) {δ M κ K bC ρ:ℝ} (d0:0≤δ) (d1:δ≤1) (m0:0≤M)
    (kp:0<κ)(Kp:0<K)(bc:0<bC)(r0:0≤ρ)(r1:ρ<1) : Specification.HighOrderRemainder s δ M κ K bC ρ := by
  apply RetainedJoin.high_order ss d0 d1 m0 kp Kp
  apply sampling ss _ (by simp) m0 kp Kp bc r0 r1
  have sn:2≤(s:ℝ):=by exact_mod_cast ss
  linarith

/-- Theorem 2.1 with arbitrary joint skewness. -/
theorem theorem_2_1 {δ M κ K bC ρ:ℝ} (d0:0≤δ)(d1:δ≤1)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (bc:0<bC)(r0:0≤ρ)(r1:ρ<1):Specification.HighOrderRemainder 2 δ M κ K bC ρ :=
  theorem_2_5 2 (by decide) d0 d1 m0 kp Kp bc r0 r1

/-- Zero joint third moments give the longer range in which b alone can be small. -/
theorem theorem_2_1_zero {q M κ K bC ρ:ℝ} (q3:3≤q)(q4:q≤4)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (bc:0<bC)(r0:0≤ρ)(r1:ρ<1):
    ∃C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p) (A:mat p),standardRows P→momentBound P q M→
    spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→RetainedJoin.third P→
    ∀T,isRectangle T→|rectangleMass P n T-gaussianBoundary A T 0|≤C*(tailScale n p q*(logCut (tailScale n p q))^(q+1)) :=
  RetainedJoin.two_term_zero q3 q4 m0 kp Kp (sampling (by decide) q3 (fun _=>q4) m0 kp Kp bc r0 r1)

end SelfNormalized.PopulationTheorems

#print axioms SelfNormalized.PopulationTheorems.theorem_2_1
#print axioms SelfNormalized.PopulationTheorems.theorem_2_5
#print axioms SelfNormalized.PopulationTheorems.theorem_2_1_zero
