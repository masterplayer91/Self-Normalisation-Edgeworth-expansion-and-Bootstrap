import SelfNormalized.Section828Nuisance
import SelfNormalized.Section828Global
import SelfNormalized.Section827SymmetryContract
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


theorem merge_slots {r k:ℕ} (i:degreeSlots p r) (j:degreeSlots p k) (h:1≤r+k) (hh:r+k≤4):
    ∃l:degreeSlots p (r+k),∀u,rawFeature p 4 i u*rawFeature p 4 j u=rawFeature p 4 l u:=by
  let q:=fun a=>(exponentAt p 4 i a:ℕ)+(exponentAt p 4 j a:ℕ)
  have sum:∑a,q a=r+k:=by
    rw [show q=fun a=>(exponentAt p 4 i a:ℕ)+(exponentAt p 4 j a:ℕ) from rfl,
        Finset.sum_add_distrib,(Finset.mem_filter.mp i.property).2,(Finset.mem_filter.mp j.property).2]
  let e:multiIndex p 4:=fun a=>⟨q a,by
    have l:q a≤r+k:=sum ▸ Finset.single_le_sum (f:=q) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
    omega⟩
  refine ⟨monomialSlot e sum ⟨h,hh⟩,?_⟩
  intro u
  rw [raw_monomialSlot]
  simp only [e,q,pow_add,Finset.prod_mul_distrib,rawFeature]

def empiricalGap (x y:Rows n p) (f:(Fin p→ℝ)→ℝ):ℝ:=
  ((∑i,f (x i))/(n:ℝ))-((∑i,f (y i))/(n:ℝ))

theorem moment_slot {r:ℕ} (i:degreeSlots p r) (h:2≤r) (x:Rows n p):
    nonlin x i=(∑a,rawFeature p 4 i (x a))/(n:ℝ):=by
  rw [nonlin,if_neg]
  intro z
  have q:= (Finset.mem_filter.mp i.property).2
  have e:=(Finset.mem_filter.mp z).2
  omega

theorem slot_delta {r:ℕ} (i:degreeSlots p r) (h:2≤r) (x y:Rows n p):
    |empiricalGap x y (rawFeature p 4 i)|≤‖nonlin x-nonlin y‖:=by
  simpa only [Pi.sub_apply,Real.norm_eq_abs,moment_slot i h,empiricalGap] using
    norm_le_pi_norm (nonlin x-nonlin y) i.val

theorem gap_sum {r:ℕ} (x y:Rows n p) (s:degreeSlots p r→ℝ)
    (f:degreeSlots p r→(Fin p→ℝ)→ℝ) (h:∀j,|empiricalGap x y (f j)|≤B):
    |empiricalGap x y (fun u=>∑j,s j*f j u)|≤(∑j,|s j|)*B:=by
  have e(v:Rows n p):(∑i,∑j,s j*f j (v i))/(n:ℝ)=∑j,s j*((∑i,f j (v i))/n):=by
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,Finset.sum_div,mul_div_assoc]
  rw [empiricalGap,e,e,←Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem shift_nonlin (d₀ x y:Rows n p):
    ‖shift d₀ x-shift d₀ y‖≤‖nonlin x-nonlin y‖:=by
  rw [shift,shift,sub_sub_sub_cancel_right]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  exact slot_delta i (by decide) x y

#print axioms shift_nonlin
end SelfNormalized.TwoRunBounds.Pop
end
