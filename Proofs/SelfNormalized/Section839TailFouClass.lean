import SelfNormalized.Section839TailFouCompare
import SelfNormalized.Section839TailFouConstants
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open EvenFit.One.Refit (polyCost)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {x y : Rows n p} {J : Finset (Fin p)}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {α b l : ℝ} {ω : Fin p → ℝ}

variable {F : Matrix (Fin p) (Fin p) ℝ} {c a Z Y v : ℝ}
variable {ν : ProbabilityMeasure ℝ} {τ : ℝ}

open EvenFit.One.Refit
variable {β σ : ℝ}

variable {h₀ C₀ : ℝ} {z : Fin p → ℝ}
/-- Relative local expansion for the actual tilted fit.  Both signs of
the threshold perturbation use the same result. -/
theorem tangent_class {U:ℝ} [NeZero n] [NeZero p] (law : dataClass P M κ K)
    (mn:0≤M) (kp : 0 < κ) (bo : 1 ≤ B) (dd : 1 ≤ D)
    (good : x ∉ originalBad M D) (fit : admissibleFit x y D B)
    (cov : ∀ j t,D^2*(crossTotal (centered y) j t/n-correl P j t)^2 ≤
      productsCoef B M*(colRisk D x j+colRisk D x t))
    (sched:minSchedule B M κ A c C₀ ≤ H) (uc:minCover B M κ K A c C₀ ≤ U)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (sn : 0 ≤ s) (paid : bill (D^3/n) s (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (tiny : 16*b ≤ 1)
    (lo : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A)
    (de : D = logSize n p) (cp : 0 < c) (gap : Gap3 ν c)
    (h : ResponseMatch w P F x y σ l α β)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j) (up : 0 < K)
    (wt : boundedWeights ν B) (mm : (∫ z,z^3 ∂(ν:Measure ℝ))=1) (ht : |τ| ≤ h₀)
    (h0 : h₀^2 ≤ C₀*D)
    (low : ∀ i,t ≤ shifted J τ z i) (high : ∀ i,|shifted J τ z i| ≤ h₀)
    (ne : J.Nonempty)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    let d := feeCol (D^3/(n:ℝ)^2) b x
    let j := ordered J
    let q := shifted J τ z
    let A₀ := fun i => F (j i)
    |(Base.sample ν n).real (tangentSet y (impulse w l α x) τ z J) -
       approximation P F j y τ σ β ν A₀ q| ≤
       (∑ i ∈ J,d i)*cover (padded F t) U J := by
  intro d j q A₀
  have cn:0≤productsCoef B M:=(show 0≤originalCoef M by unfold originalCoef;positivity).trans
    (le_max_left ..)
  obtain ⟨size,cap,ln,hl,large,ap,ah,ag,ab,big⟩:=schedule_inputs kp cp bo sched
  have a₁:=tangent_compare_relative w law kp (zero_le_one.trans bo) dd good fit cn cov
    size cap ln hl large ow sn paid rb tiny lo ld aa de cp gap h rfl fac up wt mm ht h0
    ap ah ag ab big low high ne ok
  have dn:=zero_le_one.trans dd
  have bn:0≤b:=(show 0≤D^3/n by positivity).trans rb
  have du(i:Fin p):0≤d i:=by unfold d feeCol rowFourth; positivity
  exact a₁.trans (mul_le_mul_of_nonneg_left (cover_raise F t J uc)
    (sum_nonneg fun i _=>du i))

#print axioms tangent_class
end OrdinaryWildThreeHalves.Calibration.Endpoints
