import Row28Defs
/-! Scalar Taylor along one row, with integral over a compact reference interval. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

theorem along28 {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U)
    (z v : E r p) (h a : ℝ) (ha : z+(a*h) • v ∈ U) :
    HasDerivAt (fun u : ℝ => F (z+(u*h) • v)) (h * dir v F (z+(a*h) • v)) a := by
  have dt : HasDerivAt (fun u : ℝ => z+(u*h) • v) (h • v) a := by
    simpa using (((hasDerivAt_id' a).mul_const h).smul_const v).const_add z
  have df := ((sm.contDiffAt (isOpen_U.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  simpa [dir,Function.comp_def] using df.comp_hasDerivAt a dt

theorem integral28 {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U)
    (z v : E r p) (h : ℝ) (mem : ∀ a ∈ Set.Icc (0:ℝ) 1, z+(a*h) • v ∈ U) :
    h^2 * (∫ a : Seg, (1-a.val) * dir v (dir v F) (z+(a.val*h) • v) ∂segμ) =
      F (z + h • v) - F z - h * dir v F z := by
  let y := fun a : ℝ => z+(a*h) • v
  let g := fun a : ℝ => F (y a) + ((1-a)*h) * dir v F (y a)
  let d := fun a : ℝ => h^2 * ((1-a) * dir v (dir v F) (y a))
  have sm1 : ContDiffOn ℝ ∞ (dir v F) U := dirs_smooth F sm [v]
  have sm2 : ContDiffOn ℝ ∞ (dir v (dir v F)) U := dirs_smooth F sm [v,v]
  have dg (a : ℝ) (ha : a ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt g (d a) a := by
    rw [Set.uIcc_of_le zero_le_one] at ha
    have d1 := along28 sm z v h a (mem a ha)
    have d2 := along28 sm1 z v h a (mem a ha)
    have d3 := (((hasDerivAt_id' a).const_sub 1).mul_const h).mul d2
    convert d1.add d3 using 1
    dsimp [d,y]
    ring
  have ci : ContinuousOn d (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have cy : Continuous y := by unfold y; fun_prop
    exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id' _)).mul
      (sm2.continuousOn.comp cy.continuousOn mem))
  have hm := intervalIntegral.integral_eq_sub_of_hasDerivAt dg (ci.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at hm
  have sub := integral_subtype_comap (μ:=(volume : Measure ℝ))
    (measurableSet_Icc (a:=(0:ℝ)) (b:=1)) d
  rw [← sub] at hm
  dsimp only [d,g,y] at hm
  rw [integral_const_mul] at hm
  simpa [segμ,sub_sub] using hm

end SelfNormalized.FixedEndpoint.Short
