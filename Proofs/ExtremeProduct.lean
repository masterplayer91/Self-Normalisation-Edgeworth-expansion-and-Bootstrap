import PaperVerified

noncomputable section
namespace SelfNormalized.ExtremeProduct
open Real Finset
open scoped BigOperators

/-- A product rectangle converts a scalar deficit into a dimension factor
uniformly while both exceedance probabilities are at most 2/p. -/
theorem lower (p : ℕ) (hp : 4 ≤ p) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : (p:ℝ)*b≤2) :
    exp (-4)*(p:ℝ)*(b-a) ≤ (1-a)^p-(1-b)^p := by
  have p4 : 4≤(p:ℝ) := by exact_mod_cast hp
  have b0:=ha.trans hab
  have b2 : b≤1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr p4) b0]
  have pos : 0<1-b := by linarith
  have bb : -2*b≤log (1-b) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos pos)
    have invb : 1/(1-b) ≤ 1+2*b := (div_le_iff₀ pos).mpr (by nlinarith [mul_nonneg b0 (show 0≤1-2*b by linarith)])
    rw [inv_eq_one_div];linarith
  have lb : exp (-4)≤(1-b)^p := by
    rw [←exp_log pos,←Real.exp_nat_mul]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg p)]
  have step (i:ℕ) (hi:i∈range p) :
      (1-b)^p≤(1-a)^i*(1-b)^(p-1-i) := by
    have m:=mem_range.mp hi
    have e:i+(p-1-i)+1=p:=by omega
    calc (1-b)^p=(1-b)^(i+(p-1-i))*(1-b):=by rw [←pow_succ,e]
         _ ≤ (1-b)^(i+(p-1-i)) := mul_le_of_le_one_right (pow_nonneg pos.le _) (by linarith)
         _ ≤ _ := by rw [pow_add];gcongr <;> linarith
  have h:=Finset.sum_le_sum (s:=range p) (fun i hi=> lb.trans (step i hi))
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  rw [←geom_sum₂_mul,show 1-a-(1-b)=b-a by ring,mul_comm (exp (-4))]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab)

theorem common_approximation (p : ℕ) (hp : 4≤p) {a b : ℝ} (ha : 0≤a) (hab:a≤b)
    (hb : (p:ℝ)*b≤2) (E:ℝ) :
    exp (-4)*(p:ℝ)*(b-a)/2 ≤ max |(1-a)^p-E| |(1-b)^p-E| := by
  have l:=lower p hp ha hab hb
  have v:=abs_sub_le ((1-a)^p) E ((1-b)^p)
  rw [abs_sub_comm E] at v
  linarith [le_abs_self ((1-a)^p-(1-b)^p),le_max_left |(1-a)^p-E| |(1-b)^p-E|,
     le_max_right |(1-a)^p-E| |(1-b)^p-E|]

end SelfNormalized.ExtremeProduct
#print axioms SelfNormalized.ExtremeProduct.common_approximation
