import SelfNormalized.Section836Marks
import SelfNormalized.Section835Hoeffding
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {b α l : ℝ} {x : Rows n p} {ω : Fin p → ℝ}

def markTerm (l α : ℝ) (x : Rows n p) (i : Fin n) (z : ℝ) :=
  α*markQuad w l x i*(z^2-1) + α*markCube w l x i*(z^3-1)
def impulse (l α : ℝ) (x : Rows n p) (v : Fin n → ℝ) :=
  ∑ i, markTerm w l α x i (v i)

theorem centered_mark (wt : boundedWeights ν B)
    (match3 : (∫ z,z^3 ∂(ν:Measure ℝ)) = 1) (i : Fin n) :
    (∫ z,markTerm w l α x i z ∂(ν:Measure ℝ)) = 0 := by
  have i2 : Integrable (fun z => z^2) (ν:Measure ℝ) := by
    by_contra h
    have r := integral_undef h
    exact one_ne_zero (wt.2.1.symm.trans r)
  have i3 : Integrable (fun z => z^3) (ν:Measure ℝ) := by
    by_contra h
    exact one_ne_zero (match3.symm.trans (integral_undef h))
  have u : Integrable (fun _ => (1:ℝ)) (ν:Measure ℝ) := integrable_const _
  have e2 : Integrable (fun z => z^2-1) (ν:Measure ℝ) := i2.sub u
  have e3 : Integrable (fun z => z^3-1) (ν:Measure ℝ) := i3.sub u
  unfold markTerm
  rw [integral_add (e2.const_mul _) (e3.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub i2 u,integral_sub i3 u]
  simp [wt.2.1,match3]

theorem impulse_tail [NeZero n] [NeZero p] (wt : boundedWeights ν B)
    (match3 : (∫ z,z^3 ∂(ν:Measure ℝ)) = 1)
    (kn : 0 ≤ K) (ow : ∀ j,tensorWeight w j ≤ ω j)
    (small : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b) (tiny : 16*b ≤ 1)
    (bp : 0 < b) (ln : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A) (ap : 0 < A)
    (hd : D = logSize n p) :
    (Base.sample ν n).real {v | 6*√(markCharge B A*b/D) ≤ |impulse w l α x v|} ≤
      4*(D^3/n) := by
  subst D
  have dd := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have vp : 0 < markCharge B A*b/(logSize n p)^2 := by
    unfold markCharge
    have : 0 < (B^2+1)^2 := by positivity
    positivity
  have cap := marks w (B:=B) dd kn ow small tiny ln ld aa
  rw [mul_comm] at cap
  have upper := (le_div_iff₀ (by positivity : 0 < (logSize n p)^2)).mpr cap
  have f (i : Fin n) : ∀ᵐ z ∂(ν:Measure ℝ), |markTerm w l α x i z| ≤
      markRadius w B l α x i := by
    filter_upwards [wt.2.2] with z hz
    have h (m : ℕ) : |z^m-1| ≤ B^m+1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one,abs_pow]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hz _) le_rfl
    unfold markTerm markRadius
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul (α*markCube w l x i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h 2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h 3) (abs_nonneg _))
  have z := product_tail ν _ _ (fun i => by unfold markTerm;fun_prop) f
    (centered_mark w wt match3) vp upper dp
  rw [show logSize n p*(markCharge B A*b/(logSize n p)^2) =
    markCharge B A*b/logSize n p by field_simp;ring] at z
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  exact z.trans ((le_mul_of_one_le_left (by positivity) po).trans exp_squares)
#print axioms impulse_tail
end OrdinaryWildThreeHalves.Calibration.Endpoints
