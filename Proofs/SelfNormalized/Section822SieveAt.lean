import SelfNormalized.Section822Loss
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

theorem averaged {X Y:Orient p→ℝ} {k:ℕ} {l C w z:ℝ} (nn:∀o,0≤Y o)
    (hn:0≤w) (cap:l≤C*z^k) {d e:ℝ} (de:d≤C*w*e)
    (loc:∀o, |X o-Y o|≤l*w*Y o+d) :
    |avg (fun o=>(2:ℝ)^k * X o) -avg (fun o=>(2:ℝ)^k * Y o)| ≤
      C*w*(avg (fun o=>(2*z)^k * Y o) + 2^k * e) := by
  refine (avg_sub _ _).trans ?_
  have v(o:Orient p):
      |(2:ℝ)^k*X o-2^k*Y o| ≤
        C*w*((2*z)^k*Y o+2^k*e) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity:0≤(2:ℝ)^k)]
    refine (mul_le_mul_of_nonneg_left ((loc o).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap hn) (nn o)) de))
      (by positivity)).trans_eq ?_
    rw [mul_pow];ring
  refine (avg_le v).trans_eq ?_
  rw [avg_mul,avg_add,avg_const]

/-- A two-sided intersection, after all sign orientations and with
strict inequalities. No independence between the shift and the rows
is used. -/
theorem local_error
    (data:dataClass P M κ U) (sc:Score P h L)
    (fac:∀i j,(∑l,A' i l*A' j l)=WildCountSupport.Specification.correl P i j)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M)
    (cr:projectedGap P m b ρ) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (J:Finset (Fin p)) (ne:1≤J.card) (g:Budget n p J.card m s H r L M κ U b ρ)
    {C z:ℝ} (sn:0≤s) (cn:5≤C) (gc:g.value≤C*z^J.card) :
    |Moving.lawDifferenceAt n P A' (modulus (mark h H (ceiling n p r) s)) s J| ≤
      C*(rate n p)^2 *
        (EvenFit.weight A' s z J + (2:ℝ)^J.card*(exp (logSize n p)^J.card)⁻¹) := by
  have d:=(loss_bound n p J).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cn (sq_nonneg _)) (by positivity))
  have v:=oriented data sc fac kp0 up ln mn cr bp rn rho J ne g
  simp_rw [←rate_squared] at v
  unfold Moving.lawDifferenceAt
  rw [absolute_law P n sc.meas _ _ sn J ne]
  unfold EvenFit.weight
  rw [mul_one]
  exact averaged (fun _=>measureReal_nonneg) (sq_nonneg _) gc d v

end OrdinaryWildThreeHalves.EvenFit.Signed
