import SelfNormalized.Section827CombFreq
import SelfNormalized.Section827JetPlane
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable {r s t u a:ℝ}

theorem even_symbol_uniform (hr:|r|≤5) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖evenSymbol r s t‖≤12*u^4:=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have rn:‖(r:ℂ)-1‖≤6 ∧ ‖(r:ℂ)-3‖≤8:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_ofNat,←Complex.ofReal_sub,←Complex.ofReal_sub,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [abs_le,abs_le];rw [abs_le] at hr
    constructor <;> constructor <;> linarith
  unfold evenSymbol
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  simp only [norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,one_mul,Complex.norm_ofNat]
  have z:=pow_le_pow_left₀ (abs_nonneg _) hs 2
  have q:=mul_le_mul z ht (abs_nonneg _) (sq_nonneg u)
  rw [mul_assoc ‖(r:ℂ)-1‖ (|s|^2)]
  have first:=mul_le_mul rn.1 (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _) (by norm_num)
  have snd:=mul_le_mul rn.1 q (by positivity) (by norm_num)
  have third:=mul_le_mul rn.2 (pow_le_pow_left₀ (abs_nonneg _) hs 4) (by positivity) (by norm_num)
  linarith only [first,snd,third,pow_nonneg un 4]

def leadCost (K:ℝ):ℝ:=(12+4*(2+2*K))*√(64*(2+2*K))

theorem leadCost_pos (kn:0≤K):0<leadCost K:=by unfold leadCost;positivity

variable [NeZero n] [NeZero p] {x:Rows n p}

theorem lead_moments (kn:0≤K) (size:∑i,normalizedSize x i^2≤K):
    let b:=fun i=>rowAmp (x i)/√(n:ℝ)
    12*(∑i,b i^4)≤leadCost K * √(sixthWidth x) ∧
    4*(∑i,b i^3)^2≤leadCost K * √(sixthWidth x):=by
  intro b
  let L:=2+2*K
  have ln:0≤L:=by unfold L;positivity
  have s2:(∑i,b i^2)≤L:=comb_size size
  have s6:(∑i,b i^6)≤64*sixthWidth x:=comb_six_direct x
  have bd:(∑i,b i^4)^2 ≤ 64*L*sixthWidth x:=by
    have h:=Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ:Finset (Fin n))
      (r:=fun i=>b i^4) (f:=fun i=>b i^2) (g:=fun i=>b i^6)
      (fun i _=>sq_nonneg _) (fun i _=>by positivity) (fun i _=>by ring)
    exact (h.trans (mul_le_mul s2 s6 (by positivity) ln)).trans_eq (by ring)
  have s4:∑i,b i^4 ≤ √(64*L)*√(sixthWidth x):=by
    rw [←sqrt_mul (by positivity:0≤64*L),←sqrt_sq (by positivity:0≤∑i,b i^4)]
    exact Real.sqrt_le_sqrt bd
  have s3:(∑i,b i^3)^2≤L*(∑i,b i^4):=by
    have h:=Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ:Finset (Fin n))
      (r:=fun i=>b i^3) (f:=fun i=>b i^2) (g:=fun i=>b i^4)
      (fun i _=>sq_nonneg _) (fun i _=>by positivity) (fun i _=>by ring)
    exact h.trans (mul_le_mul_of_nonneg_right s2 (by positivity))
  unfold leadCost
  rw [mul_assoc]
  constructor
  · exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg (by norm_num) ln)) s4
      (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left s3 (by norm_num:(0:ℝ)≤4)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num)) s4 (by positivity) (by positivity)

#print axioms lead_moments
#print axioms even_symbol_uniform

end SelfNormalized.TwoRunBounds
end
