import HD44.RBlockSolveJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {f g : V → ℝ}
variable {S₀ : Set (Vec n)} {E : V → Arr n}
open Tilt.Jet (Controlled)

theorem quotient_jets (sf : ContDiffAt ℝ ∞ f x) (sg : ContDiffAt ℝ ∞ g x)
    (gx : g x = 1) (bp : 1 ≤ B) (hn : 0 ≤ H) (len : vs.length ≤ 4)
    (bf : ∀ us : List V,us.Sublist vs → |jet us f x| ≤ B * H)
    (bg : ∀ us : List V,us.Sublist vs → |jet us g x| ≤ B) :
    |jet vs (fun u => f u / g u) x| ≤ (64*B)^5*H := by
  let h := fun u => f u / g u
  let d := fun u => 1-g u
  have gn : g x ≠ 0 := by rw [gx];norm_num
  have sh : ContDiffAt ℝ ∞ h x := sf.div sg gn
  have sd : ContDiffAt ℝ ∞ d x := contDiffAt_const.sub sg
  have recu : h =ᶠ[𝓝 x] f + d*h := by
    filter_upwards [sg.continuousAt.eventually_ne gn] with u hu
    simp only [h,d,Pi.add_apply,Pi.mul_apply]
    field_simp
    ring
  have base : 1 ≤ 64*B := by linarith
  suffices ∀ k : ℕ,∀ us : List V, us.Sublist vs → us.length ≤ k →
      |jet us h x| ≤ (64*B)^(k+1)*H from this 4 vs (.refl _) len
  intro k
  induction k with
  | zero =>
    intro us hu hl
    have uf := bf us hu
    rw [List.eq_nil_of_length_eq_zero (by omega : us.length = 0)] at uf ⊢
    simp only [h,jet,gx,div_one,Nat.zero_add,pow_one] at uf ⊢
    exact uf.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  | succ k ih =>
    intro us hu hl
    have l := hu.length_le.trans len
    have bn := zero_le_one.trans bp
    have pn : 1 ≤ (64*B)^(k+1) := one_le_pow₀ base
    let C := (64*B)^(k+1)*H
    have ch : H ≤ C := le_mul_of_one_le_left hn pn
    have cn := hn.trans ch
    have p : |jet us (d*h) x| ≤ 2^us.length * ((2*B)*C) := by
      apply Solve.split sd sh
      intro a b ha hb le
      cases a with
      | nil => simp only [jet,d,gx,sub_self,zero_mul,abs_zero];positivity
      | cons v a =>
        have h₁ := (Solve.shifted 1 sg (v::a)).trans
          ((add_le_add le_rfl (bg (v::a) (ha.trans hu))).trans (show |(1:ℝ)|+B ≤ 2*B by
            rw [abs_one];linarith))
        rw [abs_mul]
        exact mul_le_mul h₁ (ih b (hb.trans hu) (by simp only [List.length_cons] at le;omega))
          (abs_nonneg _) (by positivity)
    have pl : (2:ℝ)^us.length ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l).trans_eq (by norm_num)
    rw [Tilt.Jet.jet_near recu,Tilt.Jet.Score.jadd (g:=d*h) sf (sd.mul sh)]
    refine (abs_add_le _ _).trans ((add_le_add ((bf us hu).trans (mul_le_mul_of_nonneg_left ch bn))
        (p.trans (mul_le_mul_of_nonneg_right pl (by positivity)))).trans ?_)
    rw [pow_succ _ (k+1),mul_right_comm _ _ H]
    change B*C+16*(2*B*C) ≤ C*(64*B)
    nlinarith [mul_nonneg bn cn]

end Counts.SparseRank.TrialPoly
end HD44.Six
