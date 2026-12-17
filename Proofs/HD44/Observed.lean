import HD44.TruncMom
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

def rep {E : Type*} [MeasurableSpace E] (n : ℕ) (Q : ProbabilityMeasure E) :=
  fun _ : Fin n => Q
def observedCost (M A : ℝ) := A+(A*M+M)+A^2*M+A^2*(1+M)

theorem fourth_cut (h : Location n p s A) (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    Dsize n p * moment (rep n P) (cutX n s j) 4 ≤ A^2*(1+M) := by
  have u : Integrable (fun y => kept n s j y ^4) (P:Measure (Vec p)) := by
    simpa only [←pow_mul] using ((kept_bd h j).sq.sq.int (P:Measure (Vec p)))
  have hi : Integrable (fun y => 1+y j^6) (P:Measure (Vec p)) :=
    (integrable_const (1:ℝ)).add (mom.int6 j)
  have e := integral_mono u (hi.const_mul (amp n s^4))
    (fun y => show kept n s j y ^4 ≤ amp n s ^4 * (1+y j^6) by
      unfold kept; rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold core;split
      · simp; positivity
      exact scale_four _)
  rw [integral_const_mul,integral_add (integrable_const _) (mom.int6 j),
    integral_const,measureReal_univ_eq_one,one_smul] at e
  have en := (integral_nonneg (μ:=(P:Measure (Vec p))) (f:=fun x => x j^6)
    (fun _ => by positivity))
  simp only [moment,Erow,power,rep,cutX,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
    (zero_le_one.trans size_lb)).trans
  simp only [←mul_assoc] at *
  rw [mul_assoc (Dsize n p) (n:ℝ)]
  exact mul_le_mul (amp_four h) (add_le_add le_rfl (mom.mom6 j)) (by positivity) (sq_nonneg _)

theorem observed_array (h : Location n p s A) (mom : Sixth (P:Measure (Vec p)) M)
    (std : standardRows P) (mn : 0 ≤ M) (j : Fin p) :
    ArrayBound (rep n P) (cutX n s j) (tags n j) (Dsize n p) s (observedCost M A) := by
  have ap := h.Ap
  have an := zero_le_one.trans ap
  have ca : A ≤ observedCost M A := by unfold observedCost; nlinarith [mul_nonneg (sq_nonneg A) mn]
  refine ⟨ap.trans ca,size_lb,h.up.trans (mul_le_mul_of_nonneg_right ca
    (zero_le_one.trans size_lb)),fun i => kept_bd h j,
    fun i => ⟨mark_meas j,1,zero_le_one,fun z => by
      unfold tags; rw [abs_of_nonneg (mark_nn _ _)]; exact mark_le _ _⟩,
    fun _ z => (kept_cap h j z).trans ca,?_,?_,?_,?_⟩
  · intro i z
    unfold cutX kept core tags marked
    split <;>simp
  · simp only [Erow,rep,cutX,tags,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
    have r := bias_power h mom j (k:=1) (by decide) (by decide)
      (by simpa using lin_integrable mom j)
    simp only [pow_one,(std j).1,mul_zero,sub_zero] at r
    have q := (cut_freq (n:=n) mom j).trans (mul_le_of_le_one_right mn h.small)
    unfold observedCost
    linarith only [r,q,an,mul_nonneg (sq_nonneg A) mn,sq_nonneg A]
  · have v : (∫ y,y j^2 ∂(P:Measure (Vec p))) = 1 := by
      simp only [pow_two]; exact (std j).2
    have r := bias_power h mom j (k:=2) (by decide) (by decide) (var_integrable mom j)
    rw [v,mul_one] at r
    simp only [moment,Erow,rep,power,cutX,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←amp_sq h,mul_comm (amp n s^2) (n:ℝ),←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    apply r.trans
    unfold observedCost;linarith only [an,mul_nonneg an mn,mn,
      mul_nonneg (sq_nonneg A) (by positivity : 0 ≤ 1+M)]
  · apply (fourth_cut h mom j).trans
    unfold observedCost;linarith only [an,mul_nonneg an mn,mn,mul_nonneg (sq_nonneg A) mn]

theorem high_observed (h : Location n p s A) (mom : Sixth (P:Measure (Vec p)) M)
    (std : standardRows P) (mn : 0 ≤ M) (kn : 0 ≤ K) (j : Fin p) :
    (sample P n).real {x | retained x (trim x) s j} ≤
      millsPrice (observedCost M A) A * (∫ x,penalty K j x ∂sample P n)/p := by
  have b := observed_array h mom std mn j
  have w := marked_risk b h.sp (zero_le_one.trans h.Ap) pdim h.price
  have e : {x : Rows n p | retained x (trim x) s j} ⊆ highMark (cutX n s j) (tags n j) s := by
    intro x hx
    refine ⟨(mem_filter.mp hx.1).2,?_⟩
    rw [scaled_score (X:=cutX n s j) (x:=x) (z:=trim x) (j:=j) (ap h).ne' (fun _ => rfl)]
    exact hx.2
  have g : (∑ i,Erow (rep n P) (tags n j) i) ≤ ∫ x,penalty K j x ∂sample P n := by
    simp only [Erow,rep,tags,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←num_exact]
    apply integral_mono (num_int _ _) ((extra_int kn P j).add ((num_int P j).const_mul (exp K)))
    intro x
    exact (le_mul_of_one_le_left (num_nn _ _) (one_le_exp kn)).trans
      (le_add_of_nonneg_left (extra_nn _ _))
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos p : (0:ℝ) < p),mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono e) (Nat.cast_nonneg p)).trans
    (w.trans (mul_le_mul_of_nonneg_left g (mills_pos (zero_le_one.trans b.big) (zero_le_one.trans h.Ap)).le))
end Mill

end HD44.Six
