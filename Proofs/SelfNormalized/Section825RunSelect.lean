import SelfNormalized.Section825RunSmooth
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open Finset in
theorem select_le_power (f:Fin n→ℝ) (hn:∀i,0≤f i) (s:Finset (Fin n)) (k:ℕ) :
    (∑ D∈s.powersetCard k,∏ i∈D,f i) ≤ (∑ i∈s,f i)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert a s sa ih =>
    cases k with
    | zero => simp
    | succ k =>
      have out {D:Finset (Fin n)} {j:ℕ} (h:D∈s.powersetCard j) : a∉D :=
        fun m=>sa ((mem_powersetCard.mp h).1 m)
      have ds : Disjoint (s.powersetCard k.succ) ((s.powersetCard k).image (insert a)) := by
        refine Finset.disjoint_left.mpr ?_
        intro D hd hi
        obtain ⟨E,_,rfl⟩:=mem_image.mp hi
        exact out hd (mem_insert_self ..)
      have inj:Set.InjOn (insert a) (s.powersetCard k : Set (Finset (Fin n))) := by
        intro D hD E hE eq
        have e:=congrArg (fun z:Finset (Fin n)=>z.erase a) eq
        simpa only [Finset.erase_insert (out hD),Finset.erase_insert (out hE)] using e
      rw [powersetCard_succ_insert sa,Finset.sum_union ds,Finset.sum_image inj,Finset.sum_insert sa]
      have eq: (∑ D∈s.powersetCard k,∏ i∈insert a D,f i) =
          (∑ D∈s.powersetCard k,∏ i∈D,f i)*f a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun D hd=>by rw [Finset.prod_insert (out hd),mul_comm]
      rw [eq]
      refine (add_le_add (ih k.succ) (mul_le_mul_of_nonneg_right (ih k) (hn a))).trans ?_
      rw [pow_succ,pow_succ,←mul_add,add_comm _ (f a)]
      have sn:0≤∑ i∈s, f i := sum_nonneg fun i _=>hn i
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sn (le_add_of_nonneg_left (hn a)) k)
        (add_nonneg (hn _) sn)

variable [NeZero p] [NeZero n] {K:ℝ}

theorem normalized_cube (x:Fin n→Fin p→ℝ) :
    (∑ i, rowAmp (x i)^3)/(√(n:ℝ))^3 ≤
      8*(1/√(n:ℝ)+∑ i, normalizedSize x i^3) := by
  have pos:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e (i:Fin n):rowAmp (x i)^3 ≤ 8*(1+rawSize (x i)^3):=by
    have l:0≤rawSize (x i):=by
      let j:Fin p:=Classical.arbitrary _
      exact (abs_nonneg (x i j)).trans (Finset.le_sup' (fun k=>|x i k|) (Finset.mem_univ j))
    unfold rowAmp
    rcases le_total (rawSize (x i)) 1 with k|k
    · linarith only [pow_le_pow_left₀ (by positivity:0≤1+rawSize (x i)) (by linarith:1+rawSize (x i)≤2) 3,
        pow_nonneg l 3]
    linarith only [pow_le_pow_left₀ (by positivity:0≤1+rawSize (x i)) (by linarith:1+rawSize (x i)≤2*rawSize (x i)) 3]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>e i)) (by positivity:(0:ℝ)≤(√(n:ℝ))^3)).trans_eq ?_
  unfold normalizedSize
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,div_pow,←Finset.sum_div]
  field_simp
  <;> ring_nf
  <;> rw [show (√(n:ℝ))^6=(√(n:ℝ))^4*(√(n:ℝ))^2 by ring,Real.sq_sqrt pos.le]
  <;> ring

def smoothCost (K:ℝ):=(60000:ℝ)^4*8^4*scaleFactor K^2

theorem rowBill_width (x:Fin n→Fin p→ℝ) (kn:0≤K)
    (size: ∑ i, normalizedSize x i ^ 2 ≤ K) :
    rowBill x ≤ smoothCost K*sixthWidth x:=by
  have p0 : 0≤(∑ i,rowAmp (x i)^3)/(√(n:ℝ))^3 :=
    div_nonneg (Finset.sum_nonneg fun i _=>pow_nonneg (rowAmp_nn _) _) (by positivity)
  have u := pow_le_pow_left₀ p0 (normalized_cube x) 4
  rw [div_pow,←pow_mul,show (3:ℕ)*4=2*6 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)] at u
  have m:=select_le_power (fun i=>rowAmp (x i)^3) (fun i=>pow_nonneg (rowAmp_nn _) _) Finset.univ 4
  have a : (1/√(n:ℝ)+∑ i, normalizedSize x i^3)^2 ≤ scaleFactor K * √(sixthWidth x) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1/(n:ℝ)+∑ i, normalizedSize x i^4)).trans
      (tensorScale_le x kn size)
  have b:=pow_le_pow_left₀ (sq_nonneg _) a 2
  rw [mul_pow,Real.sq_sqrt (sixthWidth_pos _).le] at b
  unfold rowBill distinctFour smoothCost
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right m (show (0:ℝ)≤(n:ℝ)^6 by positivity)).trans u)
    (show (0:ℝ)≤60000^4 by norm_num)).trans ?_
  linarith only [b]
end SelfNormalized.TwoRunBounds
end
