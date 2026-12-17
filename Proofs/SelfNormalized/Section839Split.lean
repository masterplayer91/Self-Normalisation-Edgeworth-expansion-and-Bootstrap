import SelfNormalized.Section839Mixed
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

open WildCountSupport.PopulationAssembly (standardArray)
theorem cover_order (ls:l≤s) (au:0≤a) (ab:a≤b) (F:Matrix (Fin p) (Fin p) ℝ)
    (J:Finset (Fin p)):
    cover (padded F s) a J≤cover (padded F l) b J:=by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  apply mul_le_mul (pow_le_pow_left₀ au ab _) _ (joint_nn (padded_nn _ _) _) (pow_nonneg (au.trans ab) _)
  have m:upperIntersection F J s ≤ upperIntersection F J l:=
    measureReal_mono (fun _ h i hi => lt_of_le_of_lt ls (h i hi))
  rw [←atoms_are_intersections,←atoms_are_intersections] at m
  unfold padded joint
  simp only [add_mul,sum_add_distrib]
  exact add_le_add m le_rfl

theorem leg_pay (h:Fin k→Fin p) (V:Fin k→Vec p) (E:Set (Vec p))
    (w:Fin n→ℝ) (y:Rows n p):
    ∑i,leg V E (fun j=>centeredDesign id y i (h j))*w i =
    leg V E (fun j=>∑i,centeredDesign id y i (h j)*w i):=by
  simp only [leg,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro i _
  ring

theorem split_signed [NeZero p] (h:Central P F M κ U η q s)
    (hj:J.Nonempty) (y:Rows n p) (β:ℝ) (ν:ProbabilityMeasure ℝ):
    let r:=coreIndex J
    let A:=fun i=>F (r i)
    let V:=fitDual P r A
    let E:=fitFactor A ⁻¹' orthant (flatCut s)
    signedCorrection P F y s β ν J =
      (∑i,∑j,∑u,tensor V s E i j u*(∑a,c3 y (r i) (r j) (r u) a)) +
      orthantSlope V s E (extract r (gramDiff P y)) +
      leg V E (fun j=>∑i,centeredDesign id y i (r j)*rowPay P F y s β ν i):=by
  intro r A V E
  rw [signedCorrection,nominal_split,full_layer_split,←leg_pay]
  simp only [gramLayer,randomLayer,if_neg hj.ne_empty,LinearMap.comp_apply,linLayer,skew_identity,
    base_mass h.law h.kp h.up h.fac]
  unfold V E A r
  ring

theorem local_coord (h:Columns P y D C d) (j:Fin J.card):
    d (coreIndex J j)≤∑i∈J,d i:=
  single_le_sum (fun i _=>h.dn i) (J.orderEmbOfFin_mem rfl j)

theorem subset_fee (dn:∀i,b≤d i) (nn:∀i,0≤d i) (hj:J.Nonempty) :
    b≤∑i∈J,d i:=by
  obtain ⟨i,hi⟩:=hj
  exact (dn i).trans (single_le_sum (fun j _=>nn j) hi)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
