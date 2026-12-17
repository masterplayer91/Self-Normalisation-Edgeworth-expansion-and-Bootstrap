import SelfNormalized.Section822Window
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}
variable {v:ℝ}

def scalebill (n p:ℕ) (E:ℝ):=E*rate n p^2/n

theorem bills (cp:0<c) (rp:0<r) (ec:1≤E*c^4) (er:1≤E*r^2) :
    1≤scalebill n p E * (height n p c)^4 ∧ 1≤scalebill n p E * (ceiling n p r)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dn:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  unfold scalebill height ceiling
  rw [rate_squared, div_pow, mul_pow, show (4:ℕ)=2*2 by decide, pow_mul (√(n:ℝ)),
    pow_mul (√(logSize n p)), sq_sqrt np.le, sq_sqrt dp.le,div_pow,mul_pow,mul_pow,sq_sqrt dp.le]
  constructor
  · apply le_trans (b:=E*c^4*logSize n p) (one_le_mul_of_one_le_of_one_le ec dn)
    exact le_of_eq (by field_simp;ring)
  · exact er.trans_eq (by field_simp;ring)

theorem basic_cost (w1:1≤W) (kp:0<κ):
    ∃ A:ℝ, W≤A ∧ ∀(n p k:ℕ)[NeZero n][NeZero p],
      k*contourSize k κ ((W+1)*√(logSize n p))≤((k:ℝ)*A*√(logSize n p))^2 := by
  let Z:=2*((1/κ)/κ*(W+1)^2+1)
  have wn:=zero_le_one.trans w1
  have zn:0≤Z:=by unfold Z;positivity
  let A:=max W (√Z)
  have h:Z≤A^2:=(Real.sqrt_le_iff.mp (le_max_right W (√Z))).2
  refine ⟨A,le_max_left ..,?_⟩
  intro n p k _ _
  have dn:=logSize_ge_one n p
  have d:=zero_le_one.trans dn
  unfold contourSize
  rw [mul_pow,sq_sqrt d,mul_pow,sq_sqrt d,mul_pow]
  have l:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))) d
  unfold Z at l
  linarith only [l,mul_le_mul_of_nonneg_left dn (sq_nonneg (k:ℝ))]

end OrdinaryWildThreeHalves.EvenFit.Signed
