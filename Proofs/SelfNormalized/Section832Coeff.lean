import SelfNormalized.Section832MGF
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {u : ℕ → ℝ} {d : ι → ℝ} {G : Finset ι → ℝ}

def coeff (u : ℕ → ℝ) (G : Finset ι → ℝ) (j : ι) : ℝ :=
  ∑ J : Finset ι, if j ∈ J then u (J.card+1)*G J else 0

theorem coeff_nn (un : ∀ k, 0 ≤ u k) (gn : ∀ J, 0 ≤ G J) (j : ι) :
    0 ≤ coeff u G j :=
  sum_nonneg fun J _ => by split_ifs; exact mul_nonneg (un _) (gn _);exact le_rfl

theorem sum_toll (u : ℕ → ℝ) (d : ι → ℝ) (G : Finset ι → ℝ) :
    ∑ J, toll u d G J = ∑ j, coeff u G j * d j := by
  unfold coeff
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ) (t:=(univ : Finset (Finset ι)))]
  apply sum_congr rfl
  intro J _
  calc
    _ = ∑ j ∈ J, u (J.card+1)*G J*d j := by
      unfold toll
      rw [← mul_sum]; ring
    _ = _ := by
      simp only [ite_mul,zero_mul,←sum_filter,show univ.filter (fun i => i ∈ J) = J by ext; simp]

theorem sum_coeff (u : ℕ → ℝ) (G : Finset ι → ℝ) :
    ∑ j, coeff u G j = ∑ J, (J.card:ℝ)*u (J.card+1)*G J := by
  have h := sum_toll u (fun _ => 1) G
  simp only [mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro J _
  simp [toll, mul_comm]

theorem coeff_total {a b C : ℝ} (hw : ∀ J, 0 ≤ w J) (an : 0 ≤ a)
    (budget : ∀ k : ℕ, (k:ℝ) * u (k+1) ≤ C*b^k) :
    ∑ j, coeff u (cover w a) j ≤ C*generating w (b*a) := by
  rw [sum_coeff,←cover_sum,mul_sum]
  apply sum_le_sum
  intro J _
  refine (mul_le_mul_of_nonneg_right (budget J.card) (cover_nn hw an J)).trans_eq ?_
  unfold cover
  rw [mul_pow]
  ring

theorem all_tolls (hu : ∀ k, 0 ≤ u k) (hd : ∀ j, 0 ≤ d j) (hg : ∀ J, 0 ≤ G J)
    (S : Finset ι) (m : ℕ) :
    (∑ k ∈ range (m+1), layer (toll u d G) S k) ≤ ∑ j, coeff u G j * d j := by
  rw [← sum_toll]
  have q (k : ℕ) : layer (toll u d G) S k =
      ∑ J : Finset ι, if J ∈ S.powersetCard k then toll u d G J else 0 := by
    rw [← sum_filter, show univ.filter (fun J => J ∈ S.powersetCard k) = S.powersetCard k from by ext; simp];rfl
  simp_rw [q]
  rw [sum_comm]
  apply sum_le_sum
  intro J _
  refine le_trans (b:=∑ k ∈ range (m+1), if J.card = k then toll u d G J else 0) ?_ ?_
  · apply sum_le_sum
    intro k _
    split_ifs with b c c
    · exact le_rfl
    · exact (c (mem_powersetCard.mp b).2).elim
    · exact toll_nn hu hd hg J
    · exact le_rfl
  · rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact toll_nn hu hd hg J
#print axioms sum_toll
#print axioms coeff_total

end OrdinaryWildThreeHalves.AdaptiveSieve
