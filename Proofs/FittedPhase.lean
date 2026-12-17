import FittedTaylor
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FittedTaylor
open PolynomialBandShift EmpiricalFrequency EmpiricalMarks

def direction {k:ℕ}(n:ℕ)(α d:V k):V k:=α-(sqrt (n:ℝ))⁻¹ • d

theorem project_gap {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    {k n:ℕ}(v:Fin k→Ω→ℝ)(m α d:V k)(b R ρ:ℝ) (bp:0<b)
    (hn:0<n)(α1:‖α‖=1)(db:‖d‖≤sqrt (n:ℝ)/2)
    (gap:∀t∈band b R,‖∫y,liftedPhase v t y ∂μ‖≤ρ):
    ∀t:ℝ,2*b≤|t| → |t|≤R/2 →
      ‖∫y,Complex.exp (((t*linearizedRow n (fun y=>∑i,α i*v i y) (fun i y=>v i y-m i) d y:ℝ):ℂ)*Complex.I) ∂μ‖≤ρ:=by
  have sp:0<sqrt (n:ℝ):=sqrt_pos.mpr (by exact_mod_cast hn)
  let h:=(sqrt (n:ℝ))⁻¹
  let η:=direction n α d
  have hh:‖h • d‖≤1/2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp)]
    rw [←div_eq_inv_mul,div_le_iff₀ sp];linarith
  have half: 1/2≤‖η‖:=by
    have v:=norm_add_le η (h•d)
    have u:η+h•d=α:=by simp [η,direction,h]
    rw [u,α1] at v;linarith
  have two:‖η‖≤2:=(norm_sub_le ..).trans (by linarith)
  intro t lo hi
  have freq:t • η∈band b R:=by
    change b≤‖t • η‖ ∧ ‖t • η‖≤R
    rw [norm_smul,Real.norm_eq_abs];constructor
    · nlinarith only [lo,mul_le_mul_of_nonneg_left half (abs_nonneg t)]
    · nlinarith only [hi,mul_le_mul_of_nonneg_left two (abs_nonneg t)]
  let K:=t*h*∑i,d i*m i
  have pt(y): t*linearizedRow n (fun y=>∑i,α i*v i y) (fun i y=>v i y-m i) d y=
      K+∑i,(t • η) i*v i y:=by
    unfold linearizedRow
    dsimp only [K,η,direction,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,div_eq_inv_mul,Finset.sum_mul]
    ring_nf
    try simp [mul_comm,mul_left_comm,mul_assoc,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib];ring
  have phases(y):Complex.exp (((t*linearizedRow n (fun y=>∑i,α i*v i y) (fun i y=>v i y-m i) d y:ℝ):ℂ)*Complex.I)=
      Complex.exp ((K:ℂ)*Complex.I)*liftedPhase v (t•η) y:=by
    rw [pt];push_cast;dsimp only [liftedPhase];rw [add_mul,Complex.exp_add];push_cast;rfl
  simp_rw [phases];rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact gap _ freq
end SelfNormalized.FittedTaylor
