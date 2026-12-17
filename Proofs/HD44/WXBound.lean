import HD44.WXDef
import HD44.WXDiff
import HD44.WSmall
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}


theorem gen_marks (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (I : Finset (Fin p))
    (s θ : Vec p) (v : I → ℝ) (j : ι → Coord p) :
    mixedAt Y j (generating ν (amp Y I s θ v)) =
      ∫ w, evenNoise Y (signDir s θ) (signDir s (extendI I v)) j w ∂sample ν n := by
  unfold mixedAt generating markList
  rw [slot_symbolD hv (amp Y I s θ v) (fun r => quadMark Y (j r))]
  simp_rw [quadMark_eq,amp_linear]
  rfl

theorem amp_damping (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (ht : On θ I) {z : I → ℝ}
    (th : Through Y I (selectSigns I u) θ (extendI I z)) (v : I → ℝ) (hg : g ≤ κ/4) :
    exp (∑ i,amp Y I (selectSigns I u) θ v i^2/2).re ≤
      exp (MarkLF.quadratic Y (signDir (selectSigns I u) θ)/2 - g*len I v^2) := by
  rw [amp_squares ht th,energy_at ht th,exp_le_exp]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  linarith only [base_freq_lower mn kp law r cl io u v,mul_le_mul_of_nonneg_right hg
    (sq_nonneg (len I v))]

theorem cumulant_row_norm {a b r : ℂ} {w : ℝ} (wn : 0 ≤ w) (ax : ‖a‖ ≤ w)
    (vy : ‖b‖ ≤ w^2) (rr : ‖r‖ ≤ moveFourth) :
    ‖(r-3)*a^4/24+(r-1)*(a^2*b/2+b^2/2)‖ ≤ (2*moveFourth+4)*w^4 ∧
    ‖a^3/6+a*b‖ ≤ 2*w^3 := by
  have l : ‖r-3‖ ≤ moveFourth+3 := (norm_sub_le ..).trans (by norm_num; exact rr)
  have m : ‖r-1‖ ≤ moveFourth+1 := (norm_sub_le ..).trans (by norm_num; exact rr)
  have bn : 0 ≤ moveFourth := zero_le_one.trans moveFourth_one
  have s : ‖a^2*b/2+b^2/2‖ ≤ w^4 := by
    refine (norm_add_le ..).trans ?_
    simp only [norm_div,norm_mul,norm_pow]
    norm_num
    linarith only [mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ax 2) vy (norm_nonneg _) (sq_nonneg _),
      pow_le_pow_left₀ (norm_nonneg _) vy 2]
  constructor
  · refine (norm_add_le ..).trans ?_
    rw [norm_div,norm_mul,norm_mul,norm_pow]
    norm_num
    linarith only [mul_le_mul l (pow_le_pow_left₀ (norm_nonneg _) ax 4) (by positivity) (by positivity),
      mul_le_mul m s (norm_nonneg _) (by positivity),mul_nonneg (show 0 ≤ moveFourth+3 by positivity)
        (show 0 ≤ w^4 by positivity)]
  · refine (norm_add_le ..).trans ?_
    rw [norm_div,norm_pow,norm_mul]
    norm_num
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ax 3,mul_le_mul ax vy (norm_nonneg _) wn,
      pow_nonneg wn 3]

def cumulantPrice (D : ℝ) := (2*moveFourth+7)*D^2

theorem cumulantPrice_one (dp : 1 ≤ V) : 1 ≤ cumulantPrice V :=
  one_le_mul_of_one_le_of_one_le (by linarith [moveFourth_one]) (one_le_pow₀ dp)

theorem cumulant_bound {a v : Fin n → ℂ} {w : Vec n}
    (hv : ν = W₁ ∨ ν = W₂) (dp : 1 ≤ V) (kp : 1 ≤ k) (up : ∀ i,0 < w i)
    (ax : ∀ i,4*‖a i‖ ≤ w i) (vy : ∀ i,17*‖v i‖ ≤ (w i)^2) (su : (∑ i,w i^3) ≤ V^k) :
    ‖fittedCumulant (Wild45.raw ν 4) a v‖ ≤
      exp (∑ i,a i^2/2).re * (cumulantPrice V)^k := by
  let r := (Wild45.raw ν 4:ℂ)
  have rr : ‖r‖ ≤ moveFourth := by
    rw [show r = (Wild45.raw ν 4:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,moveFourth]
    rcases hv with e|e <;> rw [e] <;>
      linarith [abs_nonneg (Wild45.raw W₁ 4),abs_nonneg (Wild45.raw W₂ 4)]
  have row (i : Fin n) := cumulant_row_norm (up i).le (show ‖a i‖ ≤ w i by linarith [ax i,norm_nonneg (a i)])
    (show ‖v i‖ ≤ w i^2 by linarith [vy i,norm_nonneg (v i)]) rr
  have hu := one_le_pow₀ (n:=k) dp
  have wu (i : Fin n) : w i ≤ V^k := by
    rcases le_total (w i) 1 with h|h
    · exact h.trans hu
    exact (le_self_pow₀ h (by decide : 3 ≠ 0)).trans
      ((single_le_sum (f:=fun j => w j^3) (fun j _ => pow_nonneg (up j).le 3) (mem_univ i)).trans su)
  have w4 : (∑ i,w i^4) ≤ (V^k)^2 := by
    simp_rw [show ∀ i,w i^4=w i^3*w i from fun i => pow_succ (w i) 3]
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (wu i)
      (pow_nonneg (up i).le 3))).trans ?_
    rw [←sum_mul,sq (V^k)]
    exact mul_le_mul_of_nonneg_right su (zero_le_one.trans hu)
  have pn : 0 ≤ 2*moveFourth+4 := by linarith [moveFourth_one]
  have f := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun i _ => (row i).1))
  have e := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun i _ => (row i).2))
  rw [←mul_sum] at f e
  have h := f.trans (mul_le_mul_of_nonneg_left w4 pn)
  have d := e.trans (mul_le_mul_of_nonneg_left su (by norm_num : (0:ℝ) ≤ 2))
  rw [fittedCumulant,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_one,norm_div,norm_pow,cumulantPrice,mul_pow,←pow_mul,mul_comm 2 k,pow_mul]
  have m : 2*moveFourth+7 ≤ (2*moveFourth+7)^k :=
    le_self_pow₀ (by linarith [moveFourth_one]) (by omega)
  norm_num
  unfold r at h
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) d 2,one_le_pow₀ (n:=2) hu,
    mul_le_mul_of_nonneg_right m (sq_nonneg (V^k))]

end HD44.Six.Counts.SparseRank.Tiles
