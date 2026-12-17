import CompactShape
open MeasureTheory Real Set Filter
open scoped NNReal ContDiff Topology
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- The restrictions of a smooth joint correction to an affine slice have
the same uniform derivative bounds if its linear part has norm at most one. -/
theorem slice_bound {S:Type*}[NormedAddCommGroup S][NormedSpace ℝ S]
    {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F] {r j:ℕ}(jr:j≤r)
    (W:E×ℝ→F)(reg:ContDiff ℝ r W)(s:ℝ)(A:S→L[ℝ]E)(a:‖A‖≤1)
    (C:ℝ)(cw:∀y:E,‖iteratedFDeriv ℝ j W (y,s)‖≤C)(x:S):
    ‖iteratedFDeriv ℝ j (fun z=>W (A z,s)) x‖≤C:=by
  let B:S→L[ℝ](E×ℝ):=A.prod 0
  let H:=fun q:E×ℝ=>W ((0,s)+q)
  have be:‖B‖≤1:=B.opNorm_le_bound (by norm_num) (by
    intro z
    change max ‖A z‖ ‖(0:ℝ)‖≤_
    rw [norm_zero,max_eq_left (norm_nonneg _),one_mul]
    exact (A.le_opNorm z).trans (by nlinarith only [mul_le_mul_of_nonneg_right a (norm_nonneg z)]))
  have eqn:(fun z:S=>W (A z,s))=H∘B:=by funext z;simp [H,B]
  have hreg:ContDiff ℝ r H:=reg.comp (contDiff_const.add contDiff_id)
  rw [eqn,B.iteratedFDeriv_comp_right hreg x (by exact_mod_cast jr)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have jj:‖B‖^j≤1:=pow_le_one₀ (norm_nonneg _) be
  apply (mul_le_of_le_one_right (norm_nonneg _) jj).trans
  change ‖iteratedFDeriv ℝ j (fun q=>W ((0,s)+q)) (B x)‖≤C
  rw [iteratedFDeriv_comp_add_left]
  simpa [B] using cw (A x)

/-- Uniform smooth implicit displacements for every |h|≤δ, including h=0,
in physical units. Arbitrary contractive linear rescalings of the shift
coordinates are allowed. The bounds are independent of h and the shift. -/
theorem uniform_implicit {r:ℕ}(hr:1≤r)(g:E→E)(smooth:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ→E→E,(∀h,ContDiff ℝ r (K h)) ∧
      (∀h,|h|≤δ → ∀y,K h y=g (y+h • K h y)) ∧
      (∀h,|h|≤δ → ∀x,K h (x-h • g x)=g x) ∧
      ∀j:ℕ,j≤r → ∃C:ℝ,∀(h:ℝ)(A:E→L[ℝ]E),‖A‖≤1 →
         ∀x,‖iteratedFDeriv ℝ j (fun t=>K h (A t)) x‖≤C:=by
  obtain ⟨W,reg,fix,back,_,bounds⟩:=compact_implicit hr g smooth L lip M R δ M0 dp.le bound cut sm
  let s:=fun h=>Real.arcsin (h/δ)
  let K:=fun h=>fun y:E=>W (y,s h)
  have hs(h:ℝ)(hd:|h|≤δ):δ*Real.sin (s h)=h:=by
    have v:=abs_le.mp hd
    dsimp only [s]
    rw [Real.sin_arcsin ((le_div_iff₀ dp).mpr (by linarith)) ((div_le_iff₀ dp).mpr (by linarith))]
    field_simp
  refine ⟨K,fun h=>reg.comp (contDiff_id.prodMk contDiff_const),?_,?_,?_⟩
  · intro h hh y
    simpa only [K,hs h hh] using fix y (s h)
  · intro h hh x
    simpa only [K,hs h hh] using back x (s h)
  · intro j jr
    obtain ⟨C,bc⟩:=bounds j jr (Real.pi/2)
    refine ⟨C,?_⟩
    intro h A al x
    exact slice_bound jr W reg (s h) A al C (fun y=>bc y _ (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩)) x
end SelfNormalized.ShapeInverse
