import SelfNormalized.Section839IntPopCover
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

namespace Response
variable {m:ℕ} {z b T R:ℝ}

/-- Uniform charge for a finite collection of predicted intersections.
Doubling the base of the counting bound pays for the terminal layer. -/
theorem terminal_absorb
    (zn:0≤z) (bn:0≤b) (tn:0≤T) (small:(1/2:ℝ)^m ≤ R)
    {X G:Finset (Fin p)→ℝ}
    (localEstimate:∀J:Finset (Fin p), J.card ≤ m →
        |X J - (upperIntersection F J s + G J)| ≤ b*R*cover (padded F s) z J)
    (corr:∀J:Finset (Fin p), |G J| ≤ T*cover (padded F s) weight J) :
    let e:=fun J=>(b+T)*R*cover (padded F s) (2*max z weight) J
    (∀J:Finset (Fin p), J.card ≤ m →
        |X J - (upperIntersection F J s + G J)| ≤ e J) ∧
    (∀J:Finset (Fin p), J.card = m →
        X J ≤ 2*upperIntersection F J s+e J) := by
  intro e
  let V:=padded F s
  let Z:=max z weight
  have zp:0≤Z:=zn.trans (le_max_left ..)
  have rn:0≤R:=le_trans (by positivity) small
  have wn:∀J,0≤V J:=padded_nn _ _
  have mono(J):cover V z J≤cover V (2*Z) J:=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zn
      ((show z≤Z from le_max_left ..).trans (by linarith)) _) (joint_nn wn _)
  have last(J:Finset (Fin p))(hj:J.card=m):cover V weight J≤R*cover V (2*Z) J:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (cover_nn wn (by positivity) _))
    unfold cover
    rw [hj,←mul_assoc,←mul_pow,show 1/2*(2*Z)=Z by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wpos (le_max_right ..) _) (joint_nn wn _)
  have bound(J:Finset (Fin p))(hj:J.card≤m):
      |X J-(upperIntersection F J s+G J)| ≤ b*R*cover V (2*Z) J :=
    (localEstimate J hj).trans (mul_le_mul_of_nonneg_left (mono _) (by positivity))
  constructor
  · intro J hj
    exact (bound J hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right tn) rn) (cover_nn wn (by positivity) _))
  intro J hj
  have one:=(abs_le.mp (bound J hj.le)).2
  have two:= (le_abs_self _).trans ((corr J).trans (mul_le_mul_of_nonneg_left (last J hj) tn))
  have un:0≤upperIntersection F J s:=measureReal_nonneg
  change X J ≤ 2*upperIntersection F J s + (b+T)*R*cover V (2*Z) J
  linarith only [one,two,un]
#print axioms terminal_absorb
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
