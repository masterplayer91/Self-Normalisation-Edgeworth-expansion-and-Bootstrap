import SelfNormalized.Section835Twice
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000


def rawTotal (x : Rows n p) (j : Fin p) := ∑ i,x i j
def rawEnergy (x : Rows n p) (j : Fin p) := ∑ i,(x i j)^2

theorem energy_cs (x : Rows n p) (j : Fin p) :
    rawEnergy x j ^ 2 ≤ n*rowFourth x j := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => (x i j)^2)
  simp only [one_pow,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ←pow_mul,show (2:ℕ)*2=4 by rfl] at a
  exact a

theorem center_identity [NeZero n] (x : Rows n p) (j : Fin p) :
    n * (scatterMean x j-1) = rawEnergy x j - n - (rawTotal x j)^2/n := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have a : rawEnergy (centered x) j = rawEnergy x j - (rawTotal x j)^2/n := by
    let t := rawTotal x j / n
    change (∑ i,(x i j - t)^2) = _
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold t rawTotal rawEnergy
    field_simp
    ring
  unfold scatterMean
  rw [←sum_div,mul_sub,mul_div_cancel₀ _ np.ne',mul_one]
  change rawEnergy (centered x) j - n = _
  rw [a]
  ring

theorem small_mean {m S T N : ℝ} (dp : 0 < D) (np : 0 < N) (dn : D ≤ N)
    (h : S^2 ≤ C*D*(N+T)) (cs : T^2 ≤ N*m) :
    (S^2/N)^2 ≤ 2*C^2*D*(N+m) := by
  have a := pow_le_pow_left₀ (sq_nonneg _) h 2
  have b : (N+T)^2 ≤ 2*N*(N+m) := by nlinarith only [cs,sq_nonneg (N-T)]
  have nn : 0 ≤ N+m := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans b) (by positivity)
  rw [div_pow,div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := a
    _ = C^2*D^2*(N+T)^2 := by ring
    _ ≤ C^2*D^2*(2*N*(N+m)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left dn (show 0 ≤ C^2*D*N*(N+m) by positivity)]

theorem bias_bound [NeZero n] (x : Rows n p) (j : Fin p) {u v : ℝ}
    (h : (rawEnergy x j-n)^2 ≤ u)
    (k : (rawTotal x j ^2/n)^2 ≤ v) :
    D^2*(scatterMean x j-1)^2 ≤ 2*D^2*(u+v)/(n:ℝ)^2 := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm ((scatterMean x j-1)^2),←mul_pow,
    center_identity]
  have t : (rawEnergy x j-n-rawTotal x j^2/n)^2 ≤ 2*(u+v) := by
    nlinarith only [h,k,sq_nonneg (rawEnergy x j-n+rawTotal x j^2/n)]
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq (by ring)
#print axioms bias_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
