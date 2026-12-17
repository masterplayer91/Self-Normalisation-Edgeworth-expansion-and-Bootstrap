import SelfNormalized.Section825RunThird
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open Finset

def blend (f g:ℂ) (t:ℝ):ℂ:=g+(t:ℂ)*(f-g)
def step (n k:ℕ) (f g:ℂ) (t:ℝ):ℂ:=(n.choose k:ℂ)*(f-g)^k*(blend f g t)^(n-k)
def partialSum (n:ℕ) (f g:ℂ):ℂ:=∑ k∈Finset.range 4,step n k f g 0

theorem layer_eq (n k:ℕ) (f g:ℂ) (t:ℝ):
    layer (fun _:Fin n=>g) (fun _=>f-g) Finset.univ k t=step n k f g t:=by
  unfold layer
  have h (D:Finset (Fin n)) (hd:D∈(Finset.univ:Finset (Fin n)).powersetCard k):
      (∏ _i∈D,(f-g))*(∏ _i∈(Finset.univ \ D),(g+(t:ℂ)*(f-g))) =
        (f-g)^k * (blend f g t)^(n-k):=by
    rw [Finset.prod_const,Finset.prod_const, Finset.card_sdiff (Finset.subset_univ _),
      (Finset.mem_powersetCard.mp hd).2,card_univ,Fintype.card_fin]
    rfl
  rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_powersetCard,card_univ,
    Fintype.card_fin,nsmul_eq_mul,step,mul_assoc]

theorem interpolation (n:ℕ) (f g:ℂ):
    f^n-partialSum n f g=∫ t in (0:ℝ)..1, 4*(1-(t:ℂ))^3 * step n 4 f g t:=by
  have h:=integral_fourth_identity (fun _:Fin n=>g) (fun _=>f-g) Finset.univ
  simp_rw [layer_eq] at h
  rw [show step n 0 f g 1=f^n by simp [step,blend]] at h
  exact h

theorem remainder_bound (n:ℕ) (f g:ℂ) (bd:∀t∈Icc (0:ℝ) 1, ‖step n 4 f g t‖≤M):
    ‖f^n-partialSum n f g‖ ≤ 4*M:=by
  rw [interpolation]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4*M) ?_).trans_eq (by norm_num)
  intro α ha
  rw [uIoc_of_le zero_le_one] at ha
  have t:‖1-(α:ℂ)‖ ≤1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2])
  rw [norm_mul,norm_mul,norm_pow]
  have k:‖(4:ℂ)‖ * ‖1-(α:ℂ)‖^3 ≤ (4:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) t (n:=3))
      (by norm_num:0≤(4:ℝ))
  exact mul_le_mul k (bd α ⟨ha.1.le,ha.2⟩) (norm_nonneg _) (by norm_num)

#print axioms remainder_bound
end SelfNormalized.TwoRunBounds.Pop
end
