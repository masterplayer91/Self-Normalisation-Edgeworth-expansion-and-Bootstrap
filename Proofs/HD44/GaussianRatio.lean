import HD44.GJetRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {l y t u : ℝ} {E : Set Ω} {x : Ω → ℝ}

theorem weight_split (tn : 1 ≤ t) (yn : 0 ≤ y) (hu : exp (-(l*k)*t) ≤ u) :
    exp (y/t) ≤ exp (l*k) + u * exp (2*y) := by
  have tp := zero_lt_one.trans_le tn
  rcases le_total (y/t) (l*k) with a|a
  · exact (exp_le_exp.mpr a).trans
      (le_add_of_nonneg_right (mul_nonneg ((exp_pos _).le.trans hu) (exp_pos _).le))
  · refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    rw [←Real.exp_add]
    apply exp_le_exp.mpr
    linarith only [(le_div_iff₀ tp).mp a,div_le_self yn tn]

/-- Integrate a relative likelihood bound on a rare event. The energy
can depend on the selected coordinates. No exterior spatial integral occurs. -/
theorem relative_integral {f : Ω → ℝ} (kp : 1 ≤ k) (tn : 1 ≤ t)
    (xn : ∀ z,0 ≤ x z) (base : exp (-(l*k)*t) ≤ μ.real E)
    (hi : Integrable (fun z => exp (2*x z)) μ)
    (mg : (∫ z, exp (2*x z) ∂μ) ≤ exp (l*k))
    (bound : ∀ᵐ z ∂μ.restrict E, |f z| ≤ exp (l*k)*exp (x z/t)) :
    |∫ z in E, f z ∂μ| ≤ (2*exp (l+l))^k * μ.real E := by
  let a := exp (l*k)
  have an : 0 ≤ a := (exp_pos _).le
  have bn := measureReal_nonneg (μ:=μ) (s:=E)
  have aux := ((integrable_const (μ:=μ) a).add (hi.const_mul (μ.real E))).const_mul a
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (aux.restrict (s:=E)) ?_).trans ?_
  · filter_upwards [bound] with z hz
    rw [Real.norm_eq_abs]
    exact hz.trans (mul_le_mul_of_nonneg_left (weight_split tn (xn z) base) an)
  · have h : (∫ z in E, exp (2*x z) ∂μ) ≤ a := by
      exact (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun _ => (exp_pos _).le)) hi).trans mg
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (integrable_const _) (hi.restrict.const_mul _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
    have h₂ : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
    rw [mul_pow,←Real.exp_nat_mul, show (k:ℝ)*(l+l)=l*k+l*k by ring,Real.exp_add]
    change a*(μ.real E*a+μ.real E*_ ) ≤ 2^k*(a*a)*μ.real E
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg an bn),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg an an) bn)]

end HD44.Six.Counts.SparseRank.Tilt.Jet
