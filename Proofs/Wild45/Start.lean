import Wild45.Initial
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 350000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}
namespace Origin
theorem singleton (m : Iso ν) (p : Index) :
    Integrable (fun w => (w p.i / √(p.n:ℝ))^2) (sample ν p.n) ∧
    (∫ w,(w p.i / √(p.n:ℝ))^2 ∂sample ν p.n) ≤ (p.n:ℝ)⁻¹ := by
  have h := projection_integral ν p.i (f:=fun z => z^2) (by fun_prop) m.si
  simp only [div_pow,Real.sq_sqrt (by positivity : 0 ≤ (p.n:ℝ))]
  refine ⟨h.1.div_const _,?_⟩
  rw [integral_div,h.2,m.square,one_div]


theorem V : Tendsto (fun p => varianceSum (coeff p)) large (𝓝 1) := by
  have e := inv.const_sub 1
  rw [sub_zero] at e
  exact e.congr (fun p => (energy p).symm)

theorem U : Tendsto (fun p => fourthSum (coeff p)) large (𝓝 0) := by
  have e := (inv.const_sub 1).mul inv
  rw [mul_zero] at e
  exact e.congr (fun p => (quart p).symm)

abbrev Space := Σ p : Index, Fin p.n → ℝ
theorem Z (m : Iso ν) : Tendsto (fun z : Space => z.2 z.1.i / √(z.1.n:ℝ))
    (chance large (draws ν Index.n)) (𝓝 0) :=
  chance_squares (draws ν Index.n) (fun p w => w p.i / √(p.n:ℝ))
    (fun p => (p.n:ℝ)⁻¹) (singleton m) inv

theorem exceptional (m : Iso ν) (u : ℝ) : Tendsto (fun z : Space => (data u z.1 z.2).marked)
    (chance large (draws ν Index.n)) (𝓝 u) := by
  have e := (Z m).add_const u
  rw [zero_add] at e
  exact e.congr fun z => (mark u z.1 z.2).symm

theorem fit (m : Iso ν) (u : ℝ) : Tendsto (fun z : Space => data u z.1 z.2)
    (chance large (draws ν Index.n)) (Design.near u) :=
  Design.sample_good (k:=Index.n) (l:=large) (u:=u) m coeff V U inv Index.i
    (fun p => spike (amplitude u p.n) p.i) (exceptional m u) (regular u)
end Origin
end Wild45
