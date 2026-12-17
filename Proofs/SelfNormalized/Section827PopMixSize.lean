import SelfNormalized.Section827PopMixTransfer
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.CubeDensityChart
variable [NeZero p] [NeZero n] {D κ:ℝ} {R:Entries p} {x:Rows n p}

theorem size_near (cor:Correlation R κ U) (ds:D≤1)
    (near:‖scatterEntry (normalizedRows x)-R‖≤D):
    (∑i,normalizedSize x i^2)≤(p:ℝ)*2 ∧ sixthWidth x≤1+(p:ℝ)*8:=by
  have col (j:Fin p):∑i,normalizedRows x i j^2≤2:=by
    have h:|scatterEntry (normalizedRows x) j j-R j j|≤D:=by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (norm_le_pi_norm ((scatterEntry (normalizedRows x)-R) j) j).trans
          ((norm_le_pi_norm (scatterEntry (normalizedRows x)-R) j).trans near)
    rw [cor.diag,scatterEntry] at h
    simp only [sq]
    linarith [(abs_le.mp h).2]
  constructor
  · have row (i:Fin n):normalizedSize x i^2≤∑j,normalizedRows x i j^2:=by
      obtain ⟨j,_,h⟩:=Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty
        (fun j=>|x i j|)
      unfold normalizedSize rawSize
      rw [h,div_pow,sq_abs,←div_pow]
      exact Finset.single_le_sum (f:=fun k=>normalizedRows x i k^2) (fun _ _=>sq_nonneg _)
        (Finset.mem_univ j)
    refine (Finset.sum_le_sum (fun i _=>row i)).trans ?_
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>col j)
  have six (j:Fin p):∑i,normalizedRows x i j^6≤8:=by
    have e (i:Fin n):normalizedRows x i j^6≤normalizedRows x i j^2 *4:=by
      have v:normalizedRows x i j^2≤2:=(Finset.single_le_sum (f:=fun k=>normalizedRows x k j^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (col j)
      have k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) v 2)
        (sq_nonneg (normalizedRows x i j))
      linarith
    refine (Finset.sum_le_sum (fun i _=>e i)).trans ?_
    rw [←Finset.sum_mul];linarith [col j]
  unfold sixthWidth
  refine add_le_add ?_ ?_
  · have np:1≤(n:ℝ):=by exact_mod_cast NeZero.one_le
    exact div_le_self zero_le_one (one_le_pow₀ np)
  rw [Finset.sum_comm]
  have e:∑j,∑i,normalizedRows x i j^6≤(p:ℝ)*8:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>six j)
  simpa only [normalizedRows,div_pow,←Finset.sum_div,
    show (√(n:ℝ))^6=(n:ℝ)^3 from by rw [show 6=2*3 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]] using e

#print axioms size_near
end SelfNormalized.TwoRunBounds.Pop
end
