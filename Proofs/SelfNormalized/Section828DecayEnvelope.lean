import SelfNormalized.Section828DecayWeight
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

def light (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ):ℝ:=exp (-(lin n z y)^2/2)

theorem light_pos (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ):0≤light n z y:=(exp_pos _).le

theorem light_le (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ):light n z y≤1:=by
  unfold light;rw [exp_le_one_iff];linarith [sq_nonneg (lin n z y)]

theorem light_int (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    Integrable (light n z) (P:Measure (Fin p→ℝ)):=by
  have l:=lin_meas n z
  refine (integrable_const (1:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold light;fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (light_pos ..)]
  exact light_le ..

theorem light_mean [NeZero p] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z:RankPlane p):
    (∫ y, light n z y ∂(P:Measure (Fin p→ℝ)))≤exp (-mixRate b ρ*min 1 (firstEnergy z/n)):=by
  have e:mixture P n (z.1,0)=↑(∫ y,light n z y ∂(P:Measure (Fin p→ℝ))):=by
    unfold mixture
    rw [←integral_complex_ofReal]
    simp [mixArm,rowNormal,lin,quad,light]
  have h:=mixture_damping gap bp ru n (z.1,0)
  rw [e,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem light_bound [NeZero p] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z:RankPlane p) {f:(Fin p→ℝ)→ℂ} (h:∀y,‖f y‖≤light n z y):
    ‖∫y,f y ∂(P:Measure (Fin p→ℝ))‖≤exp (-mixRate b ρ*min 1 (firstEnergy z/n)):=
  (norm_integral_le_of_norm_le (light_int P n z) (ae_of_all _ h)).trans
    (light_mean gap bp ru n z)

#print axioms light_bound
end SelfNormalized.TwoRunBounds.Pop
end
