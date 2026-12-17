import SelfNormalized.Section827SymmetryTensor
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Cramer SelfNormalized.WildWeights
variable {x:Rows n p} {U K:ℝ}

/-- The diagonal term introduced by replacing the two marked rows with a
square of the average third tensor. -/
def jetDiagonal (x:Rows n p) (z:RankPlane p):ℂ:=
  (∑i,jetCubic x z i^2)/2*gaussCF x z

def jetFull (x:Rows n p) (z:RankPlane p):ℂ:=
  polynomialLayer 1 x z 1+polynomialLayer 1 x z 2+jetDiagonal x z

theorem jet_full_identity (x:Rows n p) (z:RankPlane p):
    jetFull x z=((∑i,jetQuartic 1 x z i)+(∑i,jetCubic x z i)^2/2)*gaussCF x z:=by
  rw [jetFull,polynomial_pair,jetDiagonal]
  ring

variable [NeZero n] [NeZero p]
theorem jet_diag_price (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (z:RankPlane p):
    ‖jetDiagonal x z‖≤128*sixthWidth x*freqAmp z^12*exp (-a*min (n:ℝ) (firstEnergy z)):=by
  have g:‖gaussCF x z‖≤exp (-a*min (n:ℝ) (firstEnergy z)):=by
    simpa [normalRest,gaussCF] using normalRest_decay damp ap ∅ (by simp) z
  rw [jetDiagonal,norm_mul,norm_div,Complex.norm_ofNat]
  refine mul_le_mul ?_ g (norm_nonneg _) (by have:=sixthWidth_pos x;positivity)
  have h(i:Fin n):‖jetCubic x z i^2‖≤4*freqAmp z^6*(rowAmp (x i)/√(n:ℝ))^6:=by
    rw [norm_pow]
    have e:‖jetCubic x z i‖≤2*(freqAmp z*rowAmp (x i)/√(n:ℝ))^3:=
      odd_price (low_slots (x i) z n).1 (low_slots (x i) z n).2
    refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
    ring
  have t:=(norm_sum_le ..).trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i))
  rw [←Finset.mul_sum] at t
  have u:=t.trans (mul_le_mul_of_nonneg_left (comb_six_direct x) (by positivity))
  refine (div_le_div_of_nonneg_right u (by norm_num:0≤(2:ℝ))).trans ?_
  rw [show 4*freqAmp z^6*(64*sixthWidth x)/2=128*sixthWidth x*freqAmp z^6 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (freqAmp_ge z) (by decide))
    (by have:=sixthWidth_pos x;positivity)

theorem jet_diag_integral (damp:PathDamping (rawFeature p 4) a x) (ap:0<a)
    (un:0≤U) {g:RankPlane p→ℂ} (wt:spectralWeight volume a m n U g):
    Integrable (fun z=>g z*jetDiagonal x z) volume ∧
      ‖∫z,g z*jetDiagonal x z‖≤128*sixthWidth x*(U*(expCost a m+1)):=by
  have hc:Continuous (jetDiagonal x):=by
    unfold jetDiagonal
    refine Continuous.mul ?_ (gaussCF_cont x)
    unfold jetCubic oddSymbol phaseS phaseT
    fun_prop
  obtain ⟨i,h⟩:=comb_integral (B:=128*sixthWidth x) ap un (by have:=sixthWidth_pos x;positivity) wt
    hc.measurable (jet_diag_price damp ap)
  exact ⟨i,(norm_integral_le_integral_norm _).trans h⟩

#print axioms jet_diag_integral

end SelfNormalized.TwoRunBounds
end
