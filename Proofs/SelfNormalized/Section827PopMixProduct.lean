import SelfNormalized.Section827PopMixScale
import SelfNormalized.Section827PopPolynomial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable {B F A:ℝ} {f g h j q:ℂ}
def rateCost (B:ℝ):ℝ:=B+4*B^2+3*B^3+4*B^4

theorem truncation_eq (n:ℕ) (f g h j q:ℂ):
    (partialSum n f h+partialSum n g h)/2-mainTerms n h q j=
      (n.choose 1:ℂ)*(((f-h)+(g-h))/2-q)*h^(n-1)+
      (n.choose 2:ℂ)*(((f-h)^2+(g-h)^2)/2-j^2)*h^(n-2)+
      (n.choose 3:ℂ)*(((f-h)^3+(g-h)^3)/2)*h^(n-3):=by
  simp [partialSum,step,blend,Finset.sum_range_succ,mainTerms]
  ring

theorem partial_bound [NeZero n] (fo:1≤F) (an:0≤A)
    (p:JetPair B (F/√(n:ℝ)) (f-h) (g-h) j q)
    (d:∀k:ℕ,k≤4→‖h^(n-k)‖≤A):
    ‖(partialSum n f h+partialSum n g h)/2-mainTerms n h q j‖≤
      (B+4*B^2+3*B^3)/(n:ℝ)^2*F^12*A:=by
  have bn:0≤B:=zero_le_one.trans p.bn
  have k₁:=layer_charge (by decide:1≤4) fo bn an p.even6 (d 1 (by decide))
  have k₂:=layer_charge (by decide:2≤4) fo (show 0≤4*B^2 by positivity) an
    (pair_charge p).1 (d 2 (by decide))
  have k₃:=layer_charge (by decide:3≤4) fo (show 0≤3*B^3 by positivity) an
    (pair_charge p).2 (d 3 (by decide))
  rw [truncation_eq]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add k₁ k₂)) k₃).trans_eq
    (by ring))

theorem fourth_bound [NeZero n] (fo:1≤F) (an:0≤A)
    (p:‖f-h‖≤B*(F/√(n:ℝ))^3) (d:∀t∈Icc (0:ℝ) 1,‖blend f h t^(n-4)‖≤A):
    ‖f^n-partialSum n f h‖≤4*(B^4/(n:ℝ)^2*F^12*A):=by
  have e:=pow_le_pow_left₀ (norm_nonneg _) p 4
  rw [mul_pow,←pow_mul,←norm_pow] at e
  exact remainder_bound n f h (fun t ht=>layer_charge (by decide:4≤4) fo
    (show 0≤B^4 by positivity) an e (d t ht))

#print axioms fourth_bound
#print axioms partial_bound

theorem product_bound [NeZero n] (fo:1≤F) (en:0≤s) (ap:0<a)
    (p:JetPair B (F/√(n:ℝ)) (f-h) (g-h) j q)
    (df:‖f‖≤exp (-a*min 1 (s/n))) (dg:‖g‖≤exp (-a*min 1 (s/n)))
    (dh:‖h‖≤exp (-a*min 1 (s/n))):
    ‖(f^n+g^n)/2-mainTerms n h q j‖≤
      rateCost B*exp (4*a)/(n:ℝ)^2*F^12*exp (-a*min (n:ℝ) s):=by
  let A:=exp (4*a)*exp (-a*min (n:ℝ) s)
  have an:0≤A:=by unfold A;positivity
  have ft:=fourth_bound fo an p.left (fun _ ht=>omit_decay le_rfl en ap df dh ht)
  have gt:=fourth_bound fo an p.right (fun _ ht=>omit_decay le_rfl en ap dg dh ht)
  have ht (k:ℕ) (hk:k≤4):‖h^(n-k)‖≤A:=by
    simpa [blend,A] using omit_decay hk en ap dh dh (left_mem_Icc.mpr zero_le_one)
  have pt:=partial_bound fo an p ht
  rw [show (f^n+g^n)/2-mainTerms n h q j=
    ((f^n-partialSum n f h)+(g^n-partialSum n g h))/2+
    ((partialSum n f h+partialSum n g h)/2-mainTerms n h q j) by ring]
  have h₁:=div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add ft gt)) (show 0≤(2:ℝ) by norm_num)
  refine (norm_add_le ..).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  exact (add_le_add h₁ pt).trans_eq (by unfold rateCost A;ring)

#print axioms product_bound
end SelfNormalized.TwoRunBounds.Pop
end
