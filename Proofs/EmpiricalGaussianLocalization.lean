import EmpiricalGaussianSlope
import LocalizedRectangles
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
theorem cdf_mono {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(s:Bool):Monotone (diagonalCdf A s):=
  fun _ _ h =>measureReal_mono (fun _ z j=>(z j).trans h)

theorem cdf_cont {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(diag:∀i,(A*A.transpose) i i=1)(s:Bool):
    Continuous (diagonalCdf A s):=by
  let μ:=factorLaw A
  let f(t:ℝ):Vec p→ℝ:=(testSet s t).indicator 1
  have rep(t:ℝ):diagonalCdf A s t=∫x,f t x ∂μ:=(integral_indicator_one (μ:=μ) (test_meas p s t)).symm
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun u=>diagonalCdf A s u) (𝓝 t) (𝓝 (diagonalCdf A s t))
  simp_rw [rep]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
    (.of_forall fun u=>(measurable_one.indicator (test_meas p s u)).aestronglyMeasurable)
    (.of_forall (fun u=>ae_of_all μ fun x=>by by_cases hx:x∈testSet s u <;> simp [f,hx]))
    (integrable_const _)
  have good(j:Fin p):∀ᵐ x ∂μ, (if s then |x j| else x j)≠t:=by
    filter_upwards [GrowingGaussian.ae_coordinate_ne A diag j t,GrowingGaussian.ae_coordinate_ne A diag j (-t)] with x bp bn
    cases s
    · exact bp
    · rcases le_or_gt 0 (x j) with h|h
      · simpa [abs_of_nonneg h] using bp
      · simp only [if_true,abs_of_neg h];intro e;apply bn;linarith
  filter_upwards [eventually_all.mpr good] with x hx
  have near(j:Fin p):∀ᶠ u in 𝓝 t,((if s then |x j| else x j)≤u ↔ (if s then |x j| else x j)≤t):=by
    rcases lt_or_gt_of_ne (hx j) with v|v
    · filter_upwards [lt_mem_nhds v] with u hu;exact iff_of_true hu.le v.le
    · filter_upwards [gt_mem_nhds v] with u hu;exact iff_of_false (not_le.mpr hu) (not_le.mpr v)
  apply tendsto_const_nhds.congr' (f₂:=fun u=>f u x)
  filter_upwards [eventually_all.mpr near] with u hu
  have eq:x∈testSet s u ↔ x∈testSet s t:=forall_congr' hu
  by_cases h:x∈testSet s t
  · simp [f,h,eq.mpr h]
  · simp [f,h,mt eq.mp h]

private theorem normal_center {L:ℝ}(ln:0≤L):
    (gaussianReal 0 1).real (Icc (-L) L)≤2*L:=by
  let f:=gaussianPDFReal 0 1
  have b(x:ℝ):f x≤1:=by
    change ScalarEdgeworth.density x≤1
    rw [ScalarEdgeworth.density_closed]
    apply mul_le_one₀ _ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    exact inv_le_one_of_one_le₀ ((le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [two_le_pi]))
  have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (-L) L) (f:=f) (C:=1) measure_Icc_lt_top (fun x _=>by simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0≤f x from gaussianPDFReal_nonneg 0 1 x)] using b x)
  have hn:0≤∫x in Icc (-L) L,f x:=setIntegral_nonneg measurableSet_Icc (fun x _=>gaussianPDFReal_nonneg 0 1 x)
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num: (1:ℝ≥0)≠0),ENNReal.toReal_ofReal hn]
  rw [Real.norm_eq_abs,abs_of_nonneg hn] at h
  simpa [Real.volume_real_Icc_of_le (show -L≤L by linarith),two_mul] using h

theorem central_band (p:ℕ) {η:ℝ}(ηp:0<η)(ηu:η≤1/2)(s:Bool) :
    ∃L U:ℝ,L<U ∧ (s=true → 0<L) ∧
      ∀A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ,(∀i,(A*A.transpose) i i=1) →
       diagonalCdf A s L<η ∧ 1-η<diagonalCdf A s U:=by
  let P:ℝ:=(p+1:ℕ)
  have P1:1≤P:=by dsimp [P];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) p]
  let v:=2*P/η
  have vp:0<v:=by dsimp [v];positivity
  have v1:1≤v:=by apply (le_div_iff₀ ηp).2;linarith
  let W:=1+2*sqrt (log v)
  have W0:0≤W:=by dsimp [W];positivity
  have tail:2*P*exp (-(W^2)/4)<η:=by
    have sq:=sq_sqrt (log_nonneg v1)
    have ex:exp (-(W^2)/4)<exp (-(log v)):=exp_lt_exp.mpr (by dsimp [W];nlinarith [sqrt_nonneg (log v)])
    rw [exp_neg,exp_log vp] at ex
    have h:=mul_lt_mul_of_pos_left ex (show 0<2*P by linarith)
    have y:2*P*v⁻¹=η:=by dsimp [v];field_simp
    simpa only [y] using h
  let L:=if s then η/4 else -(W+1)
  have band:L<W+1:=by
    change (if s then η/4 else -(W+1))<W+1
    split
    · exact lt_of_lt_of_le (by linarith only [ηu] : η/4<1) (le_add_of_nonneg_left W0)
    · linarith only [W0]
  refine ⟨L,W+1,band,fun hs=>by simp [L,hs,ηp],?_⟩
  intro A diag
  let μ:=factorLaw A
  have big:1-η<μ.real (GrowingGaussian.cube W):=by
    have h:=GrowingGaussian.cube_mass_bound A diag W0
    rw [←factorLaw_boundary A _ (GrowingGaussian.rect_measurable (GrowingGaussian.cube_rect W))] at h
    dsimp only [P] at tail;push_cast at tail h;linarith
  have sub:GrowingGaussian.cube (p:=p+1) W⊆testSet s (W+1):=by
    intro x hx j;have hj:=hx j
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith [le_abs_self (x j)]
  refine ⟨?_,big.trans_le (measureReal_mono sub)⟩
  cases s
  · have sm:testSet (p:=p+1) false L⊆(GrowingGaussian.cube W)ᶜ:=by
      intro x hx hy
      have h:=hx (0:Fin (p+1));have g:=hy (0:Fin (p+1))
      change x 0≤ -(W+1) at h;linarith [neg_abs_le (x (0:Fin (p+1))) ]
    change μ.real _<η
    apply (measureReal_mono sm).trans_lt
    have c:=measureReal_add_measureReal_compl (μ:=μ) (GrowingGaussian.rect_measurable (GrowingGaussian.cube_rect W))
    rw [measureReal_univ_eq_one] at c;linarith
  · have sl:testSet true L⊆(fun x:Vec (p+1)=>x 0)⁻¹' (Icc (-L) L):=by
      intro x hx;exact abs_le.mp (hx 0)
    have m:=measureReal_mono (μ:=μ) sl
    rw [←map_measureReal_apply (measurable_pi_apply _) measurableSet_Icc,factorLaw_marginal A diag] at m
    have hL:0≤L:=by dsimp [L];positivity
    have h:=m.trans (normal_center hL)
    change (factorLaw A).real _<η
    apply h.trans_lt;dsimp [L];linarith
end SelfNormalized.EmpiricalGaussian
