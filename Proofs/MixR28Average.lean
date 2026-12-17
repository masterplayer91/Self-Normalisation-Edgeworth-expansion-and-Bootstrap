import MixR28Proof
/-! Differentiation through arbitrary mixtures with integrable common bounds.
Joint measurability of directional derivatives follows from difference quotients. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
variable {G : Y → State p → ℝ} {W : Y → ℝ}

theorem joint_dir_meas (mf : Measurable (Function.uncurry G))
    (fg : ∀ y, Differentiable ℝ (G y)) (v : State p) :
    Measurable (Function.uncurry (fun y => dir (G y) v)) := by
  let d := fun (t : ℝ) (z : Y × State p) => t⁻¹ • (G z.1 (z.2+t • v)-G z.1 z.2)
  have md (t : ℝ) : Measurable (d t) :=
    measurable_const.smul ((mf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub mf)
  apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) md
  apply tendsto_pi_nhds.mpr
  intro z
  simpa only [d,Function.uncurry,zero_add,zero_smul,add_zero] using
    (along (fg z.1) z.2 v 0).tendsto_slope_zero_right

def Xproj (i : Fin p) : State p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (φ:=fun _ : Fin p => ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

def Yproj (i : Fin p) : State p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (φ:=fun _ : Fin p => ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

theorem fd_expand (F : State p → ℝ) (x : State p) :
    fderiv ℝ F x = (∑ i,dir F (horiz (basis i)) x • Xproj i) +
      (∑ i,dir F (vert (basis i)) x • Yproj i) := by
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  have eq : v = horiz v.1 + vert v.2 := by ext <;> simp [horiz,vert]
  have e : fderiv ℝ F x v = dir F (horiz v.1) x + dir F (vert v.2) x := by
    exact (congrArg (fderiv ℝ F x) eq).trans (map_add _ _ _)
  rw [e,dir_hv,dir_vv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl; intro i _
    exact mul_comm _ _
  · apply sum_congr rfl; intro i _
    exact mul_comm _ _

theorem fd_meas (mf : Measurable (Function.uncurry G)) (fg : ∀ y, Differentiable ℝ (G y))
    (x : State p) : Measurable (fun y => fderiv ℝ (G y) x) := by
  have d (v : State p) : Measurable (fun y => dir (G y) v x) :=
    (joint_dir_meas mf fg v).comp (measurable_id.prodMk measurable_const)
  simp_rw [fd_expand]
  exact (Finset.measurable_sum _ (fun i _ => (d _).smul_const (Xproj i))).add
    (Finset.measurable_sum _ (fun i _ => (d _).smul_const (Yproj i)))

theorem Reg.average (mf : Measurable (Function.uncurry G)) (wi : Integrable W μ)
    (fg : ∀ y, Reg k (W y) (G y)) :
    Reg k (∫ y, W y ∂μ) (fun x => ∫ y, G y x ∂μ) := by
  induction k generalizing G W
  all_goals
    have ma (x : State p) : Measurable (fun y => G y x) :=
      mf.comp (measurable_id.prodMk measurable_const)
    have ia (x : State p) : Integrable (fun y => G y x) μ :=
      wi.mono' (ma x).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact (fg y).bound _)
    have b (x : State p) : |∫ y, G y x ∂μ| ≤ ∫ y, W y ∂μ :=
      abs_integral_le_integral_abs.trans (integral_mono (ia x).abs wi (fun y => (fg y).bound x))
    first | exact ⟨mf.stronglyMeasurable.integral_prod_left'.measurable,b⟩ | skip
  case succ k ih =>
    let D := fun (x : State p) (y : Y) => fderiv ℝ (G y) x
    have di (x : State p) : Integrable (D x) μ :=
      wi.mono' (fd_meas mf (fun y => (fg y).diff) x).aestronglyMeasurable
        (ae_of_all _ fun y => (fg y).op x)
    have der (x : State p) : HasFDerivAt (fun u => ∫ y, G y u ∂μ) (∫ y, D x y ∂μ) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F:=fun u y => G y u) (F':=D) (bound:=W) (ε:=1)
        one_pos (Eventually.of_forall fun u => (ia u).aestronglyMeasurable)
        (ia x) (di x).aestronglyMeasurable _ wi
      · exact ae_of_all _ (fun y u _ => ((fg y).diff u).hasFDerivAt)
      · exact ae_of_all _ (fun y u _ => (fg y).op u)
    refine ⟨b,fun x => (der x).differentiableAt,?_⟩
    intro v
    have e : dir (fun x => ∫ y, G y x ∂μ) v = fun x => ∫ y, dir (G y) v x ∂μ := by
      funext x
      rw [dir,(der x).fderiv,ContinuousLinearMap.integral_apply (di x)]
      rfl
    rw [e,← integral_mul_const]
    exact ih (joint_dir_meas mf (fun y => (fg y).diff) v) (wi.mul_const ‖v‖)
      (fun y => (fg y).next v)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.Reg.average
