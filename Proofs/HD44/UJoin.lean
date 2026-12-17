import HD44.UJoinFiber
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general)
open Counts.SparseRank (order)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m h : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {G L A B B₀ J R S M t u : ℝ} {E : Set (Vec p)} {I : Finset (Fin p)}
variable {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}
variable {s r₀ z θ : Vec p}

/-- Population transfer from the conditional retained-law transform to the
full sample. The threshold R is paid on the original chart, and S bounds
the extra displacement incurred when the h active rows are frozen. -/
theorem joined_transfer (hp : 0 < h) (hn : h ≤ n)
    (rn : 0 ≤ R) (sn : 0 ≤ S) (jp : 0 < J) (ln : 0 ≤ L)
    (norm : ∀ j,(F j).Normalized n P A) (sc : ∀ j,(F j).Scale n P j B₀)
    (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (size : (I.card:ℝ) ≤ Dsize n p)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) (es : L*eps n p ≤ 1/64)
    (eu : eps n p ≤ 1)
    (un : 0 ≤ u) (us : u ≤ Dsize n p^2) (uc : u*B₀ ≤ logInv n p * Dsize n p)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ine : I.Nonempty) (au : moveCost n p I.card h ≤ 1)
    (Q W : RowLaw p)
    (tilt : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (eq : E = retained n F I J)
    (nz : (Q:Measure (Vec p)) E ≠ 0) (pr : (Q:Measure (Vec p)).real Eᶜ ≤ 1/8)
    (cond : (W:Measure (Vec p)) = ProbabilityTheory.cond (Q:Measure (Vec p)) E)
    (reg : ∀ m : ℕ, h ≤ 2*m → m ≤ h →
      ∀ U : ∀ j, Fin (F j).count → ℝ, (∀ j i,|U j i| ≤ R+S) →
        ‖∫ X,blockWave n F U s r₀ z t X ∂sample W m‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p))) :
    ‖∫ X in fullBase n F V R n,blockWave n F V s r₀ z t X ∂sample Q n‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      envelope A (R+S) J L I.card * (exp (-(h:ℝ)/8) +
        (sample Q n).real (fullBase n F V R n)ᶜ +
        exp ((A+1)*Dsize n p + h*mgfBill n p u L B₀-u*S)) +
      envelope A (R+S) J L I.card * (sample Q n).real (fullBase n F V R n)ᶜ := by
  let K := envelope A (R+S) J L I.card
  let C := exp (-G*((I.card:ℝ)*Dsize n p)) + K * (exp (-(h:ℝ)/8) +
    exp ((A+1)*Dsize n p + h*mgfBill n p u L B₀-u*S))
  have kn : 0 ≤ K := (exp_pos _).le
  refine le_trans (Join.average_transfer (C:=C) (K:=2*K) hn rn jp ln norm hd tr Q ?_) ?_
  · intro U
    have chart : ∀ X ∈ fullBase n F U R h,∀ j i,|after n F U X j i| ≤ R+S :=
      fun _ hx j i => (hx j i).trans (le_add_of_nonneg_right sn)
    have w := block_transfer (fullBase_meas n F U R h) (add_nonneg rn sn) jp ln
      norm hd tr ine hp au chart Q W eq nz pr cond reg
    have b := frozen_tail Q tilt norm sc std mom ht tp ln size bd es eu un us uc E R S h U
    refine w.trans ?_
    unfold C K
    linarith only [mul_le_mul_of_nonneg_left b kn]
  · unfold C K
    exact le_of_eq (by ring)

end HD44.Six.Osc.Retain
