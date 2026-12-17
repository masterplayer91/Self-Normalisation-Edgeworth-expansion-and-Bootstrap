import FiniteBandPayment
open MeasureTheory Real Set Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion FixedDimension

/-- Weighted Fourier inversion cost on a polynomial band. The constants and the
starting n depend on dimension and Gaussian damping only; the empirical row
need not satisfy Cramér's condition outside the displayed finite band. -/
theorem finite_band_integration (k:ℕ) {κ c:ℝ}(kp:0<κ)(cp:0<c):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β A B U:ℝ}, n⁻¹≤β→0≤A→0≤B→0≤U→
    ∀(F R:V k→ℂ),Measurable F→Measurable R→(∀x,‖F x‖≤A)→
     (∀ξ, 1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)→
       ‖F ξ-R ξ‖≤U*β*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     (∀ξ,(∀j,|ξ j|≤n^(11+5*(k:ℝ)))→‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
     (∀ξ, ‖R ξ‖≤B*(1+sqrt (∑j,(ξ j)^2))^8*exp (-κ*(∑j,(ξ j)^2))) →
     let σ:=n^(-10:ℝ)
     (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*(U+A+B)*β :=by
  obtain ⟨C,hC,base⟩:=fixed_frequency_integration k kp cp
  let Vc:=(sqrt (2*π))⁻¹^k*(k:ℝ)
  have vp:0≤Vc:=by dsimp [Vc];positivity
  refine ⟨C+Vc,by linarith,?_⟩
  filter_upwards [base,eventually_ge_atTop (1:ℝ)] with n dn n1
  intro β A B U βb ap bp up F R mf mr fb low far ref σ
  let T:=n^(11+5*(k:ℝ))
  have np:0<n:=by linarith
  have tp:0<T:=by dsimp [T];positivity
  have sp:0<σ:=rpow_pos_of_pos np _
  have βp:0≤β:=(inv_pos.mpr np).le.trans βb
  have lp(ξ:V k)(h:1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)):∀j,|ξ j|≤T:=by
    intro j
    have sq:(ξ j)^2≤∑i,(ξ i)^2:=Finset.single_le_sum (fun i _=>sq_nonneg (ξ i)) (Finset.mem_univ j)
    have a:|ξ j|≤sqrt (∑i,(ξ i)^2):=Real.le_sqrt_of_sq_le (by rwa [sq_abs])
    have b:n^(1/64:ℝ)≤T:=rpow_le_rpow_of_exponent_le n1 (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
    linarith
  have ll:=dn (H:=1) βb (by norm_num) ap bp up (freqClip T F) R
    (by intro ξ h;rw [freqClip,if_pos (lp ξ h)];simpa using low ξ h)
    (by intro ξ;by_cases hx:∀j,|ξ j|≤T
        · rw [freqClip,if_pos hx];exact far ξ hx
        · rw [freqClip,if_neg hx,norm_zero];positivity) ref
  simp only [one_pow,mul_one] at ll
  let G:=polyCost 8 κ
  have ub(ξ):‖R ξ‖≤B*G:=by
    let v:=∑j,(ξ j)^2
    have vn:0≤v:=Finset.sum_nonneg (fun j _=>sq_nonneg (ξ j))
    have s:1+sqrt v≤2+v:=by nlinarith [sq_nonneg (sqrt v-1),sq_sqrt vn]
    have l:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s 8) (exp_pos (-κ*v)).le
    have p:exp (-(κ/2)*v)≤1:=exp_le_one_iff.mpr (by nlinarith only [mul_nonneg kp.le vn])
    have b0:0≤G:=by dsimp [G,polyCost];positivity
    have ln:=l.trans ((poly_gaussian kp vn 8).trans (mul_le_of_le_one_right b0 p))
    exact (ref ξ).trans ((by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ln bp): B*(1+sqrt v)^8*exp (-κ*v)≤B*G)
  have charge:=finite_band_payment F R mf mr sp tp fb ub
  have cost:=finite_band_price k n1
  let X:=(sqrt (2*π)*σ)⁻¹^k
  have xp:0≤X:=by dsimp [X];positivity
  change X*((k:ℝ)*σ⁻¹^2/T^2)≤Vc*n⁻¹ at cost
  have fee:X*(A*((k:ℝ)*σ⁻¹^2/T^2))≤ A*(Vc*β):=by
    rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (cost.trans (mul_le_mul_of_nonneg_left βb vp)) ap
  have m:=mul_le_mul_of_nonneg_left charge xp
  rw [mul_add] at m
  have vbound:A*(Vc*β)≤Vc*(U+A+B)*β:=by
    calc _=(Vc*β)*A:=by ring
         _≤(Vc*β)*(U+A+B):=mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg vp βp)
         _=_:=by ring
  exact m.trans ((add_le_add ll (fee.trans vbound)).trans_eq (by ring))

#print axioms finite_band_integration
end SelfNormalized.EmpiricalCube
