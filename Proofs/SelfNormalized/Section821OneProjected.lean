import SelfNormalized.Section821OneSynthesis

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}

/-- Both approximants are evaluations of the same deterministic affine
map (followed by projection to [0,1]). The inputs are the original
Gram fluctuation and its uncentered multiplier perturbation. -/
theorem two_pass_population
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
      0<q → s≤q → |q|≤L*√(logSize n p) →
      |leftFit ν x t-projected n P A t (gramDiff P x)|+
      |leftFit ν (resample x w) q-projected n P A q (gramDiff P x+gramNoise id x w)| ≤ V (x,w):=by
  obtain ⟨C,cp₀,h⟩:=two_pass_noise wt match3 kp up cp gap ep eu mn an L
  let K:=Trilinear.priceBoth κ U L η M M₆ B
  have kn:0≤K:=Trilinear.price_both_nn kp mn _ _ _ _ _
  refine ⟨C+K,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=h n p P A data fac s sn cent
  have e:=Trilinear.population_error (n:=n) wt match3 data kp up mn ep A fac cent L
  have d:=cv.add e
  refine ⟨_,⟨d.meas,d.nn,d.int,d.est.trans ?_⟩,?_⟩
  · rw [add_mul]
    have d1:=logSize_ge_one n p
    have f:√(logSize n p)≤logSize n p:=Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans d1,by nlinarith⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sqrt_nonneg _) f 3) (Nat.cast_nonneg _)) kn)
  intro x w t q tp st tu qp sq qu
  have e₁:|fullFormula P A x t-projected n P A t (gramDiff P x)|≤
      Trilinear.error P A κ U L s x:=by
    rw [fullFormula,full_split,projected]
    exact (clamp_add ..).trans (Trilinear.base_distance data.1 kp up A fac tu sn st _)
  have e₂:|noiseFormula P A x w q-projected n P A q (gramDiff P x+gramNoise id x w)|≤
      Trilinear.error P A κ U L s (resample x w):=by
    rw [noiseFormula,noise_split,projected]
    exact (clamp_add ..).trans (Trilinear.base_distance data.1 kp up A fac qu sn sq _)
  refine le_trans ?_ (add_le_add (v x w t q tp st tu qp sq qu) (add_le_add e₁ e₂))
  rw [add_add_add_comm]
  exact add_le_add (abs_sub_le ..) (abs_sub_le ..)

theorem noise_response (n:ℕ) (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p) (w:Vec n):
    f (gramNoise id x w)=(∑i,(w i^2-1)*f (outer (x i)))/(n:ℝ):=by
  have eq:gramNoise id x w=(n:ℝ)⁻¹ • ∑i,(w i^2-1) • outer (x i):=by
    funext j l
    simp only [gramNoise,Pi.smul_apply,Finset.sum_apply,id_eq,outer,smul_eq_mul]
    ring
  rw [eq,map_smul,map_sum,smul_eq_mul]
  simp only [map_smul,smul_eq_mul]
  ring

def affineRank (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (D:Table p):=populationBase n P A t+gramResponse n P A t D

theorem affine_rowwise [NeZero n] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (x:Rows n p):
    affineRank n P A t (gramDiff P x)=populationBase n P A t+
      (∑i,gramResponse n P A t (outer (x i)-pop id P))/(n:ℝ):=by
  simp only [affineRank,apply_table,apply_rowwise]

/-- At unequal and possibly random thresholds the rank comparison splits
exactly into the change in the original affine rank and a conditionally
centered multiplier sum at each fixed second radius. -/
theorem affine_difference (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t q:ℝ) (x:Rows n p) (w:Vec n):
    affineRank n P A q (gramDiff P x+gramNoise id x w)-
      affineRank n P A t (gramDiff P x)=
    (affineRank n P A q (gramDiff P x)-affineRank n P A t (gramDiff P x))+
      (∑i,(w i^2-1)*gramResponse n P A q (outer (x i)))/(n:ℝ):=by
  rw [←noise_response]
  unfold affineRank;rw [map_add];ring

#print axioms two_pass_population

end OrdinaryWildThreeHalves.EvenFit.One
