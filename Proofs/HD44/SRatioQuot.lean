import HD44.RBlockSolveJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open Counts Counts.SparseRank
open Winner (dot freq)
open Steps
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {p n m k : ℕ} [NeZero n] [NeZero m] {I : Finset (Fin p)} {b l c B H A L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V} {S₀ : Set (Vec n)} {U : Fin p → Vec n}
theorem quotient_jets (sf : ContDiffAt ℝ ∞ f x) (sg : ContDiffAt ℝ ∞ g x)
    (gx : g x = 1) (bp : 1 ≤ B) (hn : 0 ≤ H) (len : vs.length ≤ 10)
    (bf : ∀ us : List V,us.Sublist vs → |jet us f x| ≤ B * H)
    (bg : ∀ us : List V,us.Sublist vs → |jet us g x| ≤ B) :
    |jet vs (fun u => f u / g u) x| ≤ (4096*B)^11*H := by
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
  have base : 1 ≤ 4096*B := by linarith
  suffices ∀ k : ℕ,∀ us : List V, us.Sublist vs → us.length ≤ k →
      |jet us h x| ≤ (4096*B)^(k+1)*H from this 10 vs (.refl _) len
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
    have pn : 1 ≤ (4096*B)^(k+1) := one_le_pow₀ base
    let C := (4096*B)^(k+1)*H
    have ch : H ≤ C := le_mul_of_one_le_left hn pn
    have cn := hn.trans ch
    have p : |jet us (d*h) x| ≤ 2^us.length * ((2*B)*C) := by
      apply TrialPoly.Solve.split sd sh
      intro a b ha hb le
      cases a with
      | nil => simp only [jet,d,gx,sub_self,zero_mul,abs_zero];positivity
      | cons v a =>
        have h₁ := (TrialPoly.Solve.shifted 1 sg (v::a)).trans
          ((add_le_add le_rfl (bg (v::a) (ha.trans hu))).trans (show |(1:ℝ)|+B ≤ 2*B by
            rw [abs_one];linarith))
        rw [abs_mul]
        exact mul_le_mul h₁ (ih b (hb.trans hu) (by simp only [List.length_cons] at le;omega))
          (abs_nonneg _) (by positivity)
    have pl : (2:ℝ)^us.length ≤ 1024 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l).trans_eq (by norm_num)
    rw [Tilt.Jet.jet_near recu,Tilt.Jet.Score.jadd (g:=d*h) sf (sd.mul sh)]
    refine (abs_add_le _ _).trans ((add_le_add ((bf us hu).trans (mul_le_mul_of_nonneg_left ch bn))
        (p.trans (mul_le_mul_of_nonneg_right pl (by positivity)))).trans ?_)
    rw [pow_succ _ (k+1),mul_right_comm _ _ H]
    change B*C+1024*(2*B*C) ≤ C*(4096*B)
    nlinarith [mul_nonneg bn cn]

open Tilt.Jet (jet_near)
open Tilt.Jet.Score (jproduct)

theorem jexp10 (hf : ContDiffAt ℝ ∞ f x) (hz : f x = 0)
    (ap : 1 ≤ A)
    (cost : ∀ us : List V,us.Sublist vs → |jet us f x| ≤ A)
    (lim : vs.length ≤ 10) :
    |jet vs (fun y => exp (f y)) x| ≤ (1024*A)^vs.length := by
  suffices ∀ d : ℕ, ∀ us : List V,us.Sublist vs → us.length ≤ d →
      |jet us (fun y => exp (f y)) x| ≤ (1024*A)^d from this _ vs (.refl _) le_rfl
  intro d
  have an := zero_le_one.trans ap
  induction d with
  | zero =>
    intro us _ h
    rw [List.eq_nil_of_length_eq_zero (by omega : us.length = 0)]
    simp [jet,hz]
  | succ d ih =>
    intro us hus le
    have pos : 1 ≤ 1024*A := by linarith
    cases us with
    | nil => simpa [jet,hz] using (one_le_pow₀ pos (n:=d+1))
    | cons v ws =>
      have near : along v (fun y => exp (f y)) =ᶠ[𝓝 x]
          (fun y => exp (f y)) * along v f := by
        filter_upwards [diff_near hf] with y h
        rw [along,h.hasFDerivAt.exp.fderiv]
        rfl
      have ll := hus.length_le.trans lim
      rw [List.length_cons] at le ll
      rw [jet,jet_near near]
      refine (jproduct (f:=fun y => exp (f y)) (g:=along v f)
        hf.exp (smooth_along hf v) (A:=(1024*A)^d * A) ?_).trans ?_
      · intro a b l r
        rw [abs_mul]
        exact mul_le_mul (ih a ((l.cons v).trans hus) (l.length_le.trans (by omega)))
          (cost (v::b) ((r.cons₂ v).trans hus)) (abs_nonneg _) (by positivity)
      · refine (mul_le_mul_of_nonneg_right (show (2:ℝ)^ws.length ≤ 1024 from
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            (by omega : ws.length ≤ 10)).trans_eq (by norm_num)) (by positivity)).trans_eq ?_
        rw [pow_succ];ring


end HD44.Six.Osc.Cubic.Observed.Canon
