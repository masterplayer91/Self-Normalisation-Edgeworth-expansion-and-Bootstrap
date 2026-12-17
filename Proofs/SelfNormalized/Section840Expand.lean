import SelfNormalized.Section840Noise
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 6000000

theorem fit_project3 (V:Fin k→Vec p) (u:Vec k) (w:Vec p):
    fitCubic (fitDirection V u) (fitDirection V u) (fitDirection V u) w =
    ∑a,∑b,∑c,(u a*u b*u c)*fitCubic (V a) (V b) (V c) w:=by
  simp only [fitCubic,fitDirection,sum_mul,mul_sum]
  have shift (f:Fin p→Fin p→Fin p→Fin k→ℝ):
      (∑i,∑j,∑l,∑a,f i j l a)=∑a,∑i,∑j,∑l,f i j l a:=by
    simp_rw [show ∀i j,(∑l,∑a,f i j l a) = ∑a,∑l,f i j l a from fun i j=>sum_comm]
    simp_rw [show ∀i,(∑j,∑a,∑l,f i j l a)=∑a,∑j,∑l,f i j l a from fun i=>sum_comm]
    exact sum_comm
  conv_lhs =>
    rw [shift]
    arg 2;ext a
    rw [shift]
    arg 2;ext b
    rw [shift]
  conv_rhs =>
    rw [sum_comm]
    arg 2;ext b;rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro c _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro l _
  ring

theorem fit_project2 (V:Fin k→Vec p) (u v:Vec k) (w:Vec p):
    fitQuadratic (fitDirection V u) (fitDirection V v) w =
    ∑a,∑b,(u a*v b)*fitQuadratic (V a) (V b) w:=by
  simp only [fitQuadratic,fitDirection,sum_mul,mul_sum]
  have shift (f:Fin p→Fin p→Fin k→ℝ):
      (∑i,∑j,∑a,f i j a)=∑a,∑i,∑j,f i j a:=by
    simp_rw [show ∀i,(∑j,∑a,f i j a) = ∑a,∑j,f i j a from fun i=>sum_comm]
    exact sum_comm
  conv_lhs =>
    rw [shift]
    arg 2;ext a
    rw [shift]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
