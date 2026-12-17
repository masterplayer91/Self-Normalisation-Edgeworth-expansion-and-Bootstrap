import SelfNormalized.Section835Weighted
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {L : ℝ}

def coreData (x : Rows n p) (H : ℝ) := ∀ j, coreOK (fun i => x i j) H

def firstFailure (x : Rows n p) (B H : ℝ) : Set (Fin n → ℝ) :=
  {w | ¬(∀ i, |w i| ≤ B)} ∪ {w | ∃ j, ¬weightOK (fun i => x i j) w H}

theorem firstFailure_bound (m : boundedWeights ν B) (ho : 1 ≤ H) (x : Rows n p) :
    (sample ν n).real (firstFailure x B H) ≤ p*(5*gramPrice n B H) := by
  have ev : ∀ᵐ w ∂sample ν n, ∀ i, |w i| ≤ B :=
    ae_all_iff.mpr fun i => (sample_row_preserving ν i).quasiMeasurePreserving.ae m.2.2
  have z : (sample ν n).real {w | ¬(∀ i, |w i| ≤ B)} = 0 := by
    rw [measureReal_def,ae_iff.mp ev,ENNReal.toReal_zero]
  unfold firstFailure
  refine (measureReal_union_le ..).trans ?_
  rw [z,zero_add,Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (s:=univ) (fun j _ => weighted_tails m ho (fun i => x i j))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def discardCost (ν : ProbabilityMeasure ℝ) (J : Finset (Fin p)) (y : Rows n p) (t : ℝ) :=
  ∑ j ∈ Jᶜ, (sample ν n).real {w | t < component (draw y w) j}

def scalarPrice (C L A B τ : ℝ) := fitMultiplier C L A B*(1+1/(fitExponent C A B*τ))

def bothFits (ν : ProbabilityMeasure ℝ) (x : Rows n p) (J : Finset (Fin p))
    (t b e : ℝ) :=
  discardCost ν J x t ≤ b ∧
  ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ e ∧
    ∀ w ∉ E, discardCost ν J (draw x w) t ≤ b

/-- One score-level threshold controls both the fit on x and the fit
on every retained first multiplier sample. The bound is a function of
the original rows only. -/
theorem both_of_mills [NeZero n] [NeZero p] {J : Finset (Fin p)} {τ R : ℝ} {ω : Fin p → ℝ}
    (m : ScalarMills (sample ν n) δ C) (dp : 0 < δ) (cn : 0 ≤ C)
    (wt : boundedWeights ν B) (bt : 1 ≤ B) (ho : 1 ≤ H)
    (cb : CentralBound p t D L A) (eq : r = D^3/(n:ℝ)^2) (sz : n*r ≤ 1)
    (cut : r*H^4 ≤ 1) (large : A^2*(2*energyConst B) ≤ δ^4*D)
    (rp : 0 ≤ R) (tp : 0 < τ) (tu : τ ≤ 1) (ow : ∀ j, (1:ℝ)/p ≤ ω j)
    (fail : ∀ j ∈ Jᶜ, τ ≤ r*∑ i, (x i j)^4) (ok : coreData x H) :
    bothFits ν x J t (scalarPrice C L A B τ * bill R (fitExponent C A B) r ω x)
      (p*(5*gramPrice n B H)) := by
  have rn : 0 ≤ r := eq.symm ▸ (show 0 ≤ D^3/(n:ℝ)^2 by have := cb.dim;positivity)
  have rs := (le_mul_of_one_le_left rn
    (show (1:ℝ) ≤ n by exact_mod_cast NeZero.pos n)).trans sz
  have h (y : Rows n p) (g : ∀ j, fittedSafe x y j D r B) :=
    sum_columns m dp cn cb rn rs sz large rp tp tu ow fail (fun j _ => g j)
  refine ⟨h x (fun j => direct_safe j cb.dim.le eq cut bt (ok j)),
    firstFailure x B H,firstFailure_bound wt ho x,?_⟩
  intro w hw
  have cap : ∀ i, |w i| ≤ B := not_not.mp (fun a => hw (Or.inl a))
  have good (j : Fin p) : weightOK (fun i => x i j) w H :=
    not_not.mp (fun a => hw (Or.inr ⟨j,a⟩))
  exact h (draw x w) (fun j => refitted_safe j cb.dim.le eq cut cap (ok j) (good j))

#print axioms both_of_mills
end OrdinaryWildThreeHalves.Calibration.Endpoints
