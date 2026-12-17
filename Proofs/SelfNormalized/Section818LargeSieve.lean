import SelfNormalized.Section818LargeWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)
private def alt (k n : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (-1:ℝ)^i * n.choose i

private theorem alt_succ (k n : ℕ) : alt k (n+1) = (-1:ℝ)^k * n.choose k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt, sum_range_succ]
    change alt k (n+1) + _ = _
    rw [ih, pow_succ, Nat.choose_succ_succ]
    push_cast
    ring

private theorem alt_zero (k : ℕ) : alt k 0 = 1 := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt, sum_range_succ]
    simpa [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ k)] using ih

private theorem alt_bounds (k n : ℕ) :
    (Even k → (if n = 0 then (1:ℝ) else 0) ≤ alt k n) ∧
    (Odd k → alt k n ≤ (if n = 0 then (1:ℝ) else 0)) := by
  cases n with
  | zero => simp [alt_zero]
  | succ n =>
    rw [alt_succ]
    simp only [Nat.succ_ne_zero, if_false]
    exact ⟨fun h => by rw [h.neg_one_pow, one_mul]; positivity,
           fun h => by rw [h.neg_one_pow, neg_one_mul]; simp⟩

private theorem level_count {p : ℕ} (w : Weights p) (i : ℕ) :
    level w i = ∑ B, w B * (B.card.choose i : ℝ) := by
  unfold level intersection
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← Finset.mul_sum, Finset.sum_boole]
  have he : ((univ : Finset (Fin p)).powersetCard i).filter (fun J => J ⊆ B) = B.powersetCard i := by
    ext J; simp [Finset.mem_powersetCard, and_comm]
  rw [he, Finset.card_powersetCard]

private def partialSum {p : ℕ} (w : Weights p) (r : ℕ) : ℝ :=
  ∑ i ∈ range (r+1), (-1:ℝ)^i * level w i

private theorem partial_count {p : ℕ} (w : Weights p) (r : ℕ) :
    partialSum w r = ∑ B, w B * alt r B.card := by
  unfold partialSum alt
  simp_rw [level_count, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro B _
  apply sum_congr rfl; intro i _
  ring

private theorem empty_atom {p : ℕ} (w : Weights p) :
    w ∅ = ∑ B, w B * (if B.card = 0 then 1 else 0) := by
  simp [mul_ite, Finset.card_eq_zero]

private theorem sandwich {p : ℕ} (P : Weights p) (hp : ∀ B, 0 ≤ P B) (r : ℕ) :
    (Even r → P ∅ ≤ partialSum P r) ∧ (Odd r → partialSum P r ≤ P ∅) := by
  rw [partial_count,empty_atom P]
  exact ⟨fun h => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ((alt_bounds r B.card).1 h) (hp B),
         fun h => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ((alt_bounds r B.card).2 h) (hp B)⟩


def affineLayer (f : Finset (Fin p) → ℝ) (m:ℕ):=
  ∑ J∈(univ:Finset (Fin p)).powersetCard m, f J

def affinePartial (f : Finset (Fin p) → ℝ) (m:ℕ):=
  ∑ i ∈ range m, (-1:ℝ)^i * affineLayer f i

theorem affine_sieve (P:Weights p) (nn:∀J,0≤P J) (f:Finset (Fin p)→ℝ)
    {m:ℕ} (mp:1≤m):
    |P ∅-affinePartial f m| ≤
      (∑i∈range (m+1),∑J∈(univ:Finset (Fin p)).powersetCard i,|intersection P J - f J|)+
      |affineLayer f m|:=by
  let E:=∑i∈range (m+1),∑J∈(univ:Finset (Fin p)).powersetCard i,|intersection P J - f J|
  have bound (r:ℕ) (le:r≤m): |partialSum P r - affinePartial f (r+1)|≤E:=by
    unfold partialSum affinePartial
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ le))
      (fun i _ _=>sum_nonneg (fun _ _=>abs_nonneg _)))
    apply sum_le_sum
    intro i _
    rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    unfold level affineLayer
    rw [←sum_sub_distrib]
    exact abs_sum_le_sum_abs ..
  have b₁:=bound (m-1) (by omega)
  rw [Nat.sub_add_cancel mp] at b₁
  have b₂:=bound m le_rfl
  have d:|affinePartial f (m+1)-affinePartial f m|=|affineLayer f m|:=by
    unfold affinePartial
    rw [sum_range_succ,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have g:= (abs_sub_le (partialSum P m) (affinePartial f (m+1)) (affinePartial f m)).trans
    (add_le_add b₂ d.le)
  have u:=(b₁.trans (le_add_of_nonneg_right (abs_nonneg (affineLayer f m))))
  obtain ⟨g₁,g₂⟩:=abs_le.mp g
  obtain ⟨u₁,u₂⟩:=abs_le.mp u
  have z : m-1+1=m:=by omega
  rcases Nat.even_or_odd (m-1) with e|o
  · have t:=e.add_odd odd_one
    rw [z] at t
    exact abs_le.mpr ⟨g₁.trans (sub_le_sub_right ((sandwich P nn m).2 t) _),
      (sub_le_sub_right ((sandwich P nn (m-1)).1 e) _).trans u₂⟩
  · have t:=o.add_odd odd_one
    rw [z] at t
    exact abs_le.mpr ⟨u₁.trans (sub_le_sub_right ((sandwich P nn (m-1)).2 o) _),
      (sub_le_sub_right ((sandwich P nn m).1 t) _).trans g₂⟩

end OrdinaryWildThreeHalves.EvenFit
end
