import SelfNormalized.Section832Fee
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Gate
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {P V N F Z D L h B H : ℝ} {J : Finset ι} {d : ι → ℝ}

def gateSchedule (P L : ℝ) := schedule (16*price P L) 9

theorem gate_mono (pn : 0 ≤ P) (L : ℝ) : Monotone (gateSchedule P L) :=
  schedule_mono (by unfold price; positivity) 9

theorem gate_nonneg (pn : 0 ≤ P) (L : ℝ) (k : ℕ) : 0 ≤ gateSchedule P L k := by
  unfold gateSchedule schedule price; positivity

theorem gate_budget (pn : 0 ≤ P) (L : ℝ) (k : ℕ) :
    (k:ℝ)*gateSchedule P L (k+1) ≤ (16*price P L*2^9)*(2*2^9)^k :=
  schedule_budget (by unfold price;positivity) 9 k

/-- Apply to F equal to the unnormalised sum of fourth powers on J,
Z equal to marksFee, and H at most h times the square root of D. -/
theorem gate_pass (pn : 0 ≤ P) (np : 0 < N) (fn : 0 ≤ F) (zn : 0 ≤ Z)
    (d1 : 1 ≤ D) (bn : 0 ≤ B) (hn : 0 ≤ h) (hp : 0 ≤ H) (hv : H ≤ h*√D)
    (budget : D^3*F/N^2 + D^2*Z ≤ ∑ j ∈ J, d j)
    (ok : admissible (gateSchedule P (6*(B+1)*h)) d J) :
    fee J.card P (scale J.card B H) F N Z ≤ 1/16 := by
  let L := 6*(B+1)*h
  let k : ℝ := J.card
  have kn : 0 ≤ k := Nat.cast_nonneg _
  have ln : 0 ≤ L := by unfold L; positivity
  have v : scale k B H ≤ L*(1+k)*√D := by
    unfold scale L
    exact (mul_le_mul_of_nonneg_left hv (show 0≤6*(B+1)*(1+k) by positivity)).trans_eq (by ring)
  have g := fee_ceiling pn kn np fn zn d1 ln (by unfold scale;positivity) v
  have b := g.trans (mul_le_mul_of_nonneg_left budget (by unfold price;positivity))
  have s := sum_le_sum (s:=J) (fun j hj => ok j hj)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at s
  change 16*price P L*(1+k)^9*(∑ j ∈ J, d j) ≤ k at s
  have a : 16*(1+k)*fee k P (scale k B H) F N Z ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_left b (show 0 ≤ 16*(1+k) by positivity)) ?_
    exact le_trans (b:=16*price P L*(1+k)^9*(∑ j ∈ J, d j)) (le_of_eq (by ring)) s
  apply le_of_mul_le_mul_left _ (show 0 < 16*(1+k) by positivity)
  exact a.trans (by linarith)

theorem block_budget {n : ℕ} {X : Fin n → ι → ℝ} (ne : J.Nonempty)
    (zn : 0 ≤ Z) (dn : 0 ≤ D) :
    D^3*(∑ j ∈ J, ∑ i, (X i j)^4)/(n:ℝ)^2 + D^2*Z ≤
      ∑ j ∈ J, ((D^3/(n:ℝ)^2)*(∑ i, (X i j)^4) + D^2*Z) := by
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast card_pos.mpr ne))
#print axioms gate_pass
#print axioms block_budget
end OrdinaryWildThreeHalves.AdaptiveSieve.Gate
