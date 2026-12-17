import ShortCenterStrip
import MixSplitRange
import MixSmoothBudget
import MixSmoothTubes
import MixSplitInject
import MixR28Ratio
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient CutProjection ShiftedInversion MeasureTheory Real Filter Finset OperatorCylinder
open scoped BigOperators Topology
variable {p k n m s : ℕ} {q M b ρ L σ ε K : ℝ}
set_option maxHeartbeats 900000

/-- Adding Gaussian noise at bandwidth n^(-(6s+4)) costs at most the
target signed cancellation order uniformly over translated rectangles. -/
theorem remove_noise (p s : ℕ) (hp : 0 < p) (qp : 0 < q)
    (M : ℝ) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, m ≤ n → n ≤ 8*m → ∀ P : RowLaw p,
      momentBound P q M → projectedGap P p b ρ →
      ∀ B, isRectangle B → ∀ u w : State p, ‖u‖ ≤ (s:ℝ) → ‖w.1‖ ≤ (n:ℝ) →
      |(∫ y,accept Shield.denom B (u+w+inject n (Smooth.block (boundedLaw P L) n y))
            ∂goodRows P L m) -
        (∫ z,Smooth.smoothLaw P L m n ((n:ℝ)^(-((6*s+4:ℕ):ℝ))) z *
          accept Shield.denom B (u+w+inject n z))| ≤ C*(stepSize n)^(3*s) := by
  obtain ⟨K,kn,ratio⟩ := ratio_bound
  obtain ⟨E,ep,strip_bd⟩ := exp_strip p
  have ap : 0 ≤ ((6*s+4:ℕ):ℝ) := by positivity
  filter_upwards [bounded_component p (M:=M) qp bp r0 r1,
    Smooth.bounded_smoothing p 0 hp qp M bp r0 r1 ap] with L hL h
  obtain ⟨D,dp,fin⟩ := h
  let H := 1+(s:ℝ)+2*(L+L^2+1)
  have lh := hL.1
  have hpos : 0 < H := by unfold H; positivity
  let F := ∫ z, ‖z‖ ∂freq (p+p)
  have fn : 0 ≤ F := integral_nonneg fun _ => norm_nonneg _
  let C := F+p*(2*(D*E*(1+H*K)))
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [fin,eventually_gt_atTop 0] with n hn np
  intro m mn nm P mom gap B recB u w hu hw
  obtain ⟨I,hi,rfl⟩ := recB
  let σ := (n:ℝ)^(-((6*s+4:ℕ):ℝ))
  let T := (n:ℝ)^(3*s)
  have sp : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have tp : 0 < T := by unfold T; positivity
  obtain ⟨near,tb,ts⟩ := noise_budget s np hpos.le kn
  obtain ⟨prob,fs⟩ := hn m mn nm P mom gap
  letI : IsProbabilityMeasure (boundedLaw P L) := prob
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  have mass1 : (P:Measure (Vec p)).real (discard L) < 1 :=
    (hL.2 P mom gap).1.trans_lt (by linarith)
  have bd := signal_range np mn lh P mass1 s u w hu hw
  let μ := goodRows P L m
  let X := Smooth.block (m:=m) (boundedLaw P L) n
  have mx : Measurable X := Smooth.block_m _ _ _
  have diff := mismatch μ X mx sp np (u+w) I hi kn ratio near bd
  apply diff.trans
  let ε := σ*T+((n:ℝ)*H)*(K*(σ*T))
  have en : 0 ≤ ε := by unfold ε; positivity
  have tube := tubes_bound μ X mx sp n (u+w) I dp.le fs (exp_strip_integrable _) strip_bd en
  apply (add_le_add (noise_markov (p+p) tp) tube).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ts cp.le)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tb
      (mul_nonneg dp.le ep.le)) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg p))).trans
  unfold C F T
  exact le_of_eq (by ring)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.remove_noise
