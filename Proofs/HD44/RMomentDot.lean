import HD44.RMomentScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} [NeZero m] {S : Set (Vec m)} {h : Vec m} {c B L q : ℝ}


theorem moment_restricted (cp : 0 < c) (cq : c ≤ q) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (hh : dot h h ≤ B*k/q^2) :
    IntegrableOn (fun x => |dot h x|^12) S (freq m) ∧
    (∫ x in S,|dot h x|^12 ∂freq m) ≤
      (Nat.factorial 12:ℝ)*((exp (momentExponent c B L))^k+8)*(freq m).real S := by
  obtain ⟨ih,bh⟩ := rescaled_exp cp cq bn ln base hh
  let c₁₂ := (Nat.factorial 12:ℝ)
  have pos : 0 < c₁₂ := by unfold c₁₂; positivity
  have b (x : Vec m) : |dot h x|^12 ≤ c₁₂ * exp |dot h x| := by
    rw [mul_comm,←div_le_iff₀ pos]
    exact pow_div_factorial_le_exp _ (abs_nonneg _) _
  have im := ih.const_mul c₁₂
  have i : IntegrableOn (fun x => |dot h x|^12) S (freq m) := by
    refine im.mono' (Measurable.aestronglyMeasurable (by unfold dot;fun_prop)) (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using b x
  refine ⟨i,(integral_mono i im b).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left bh pos.le

theorem marked_dot (ms : MeasurableSet S) (cp : 0 < c) (cq : c ≤ q)
    (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (hh : dot h h ≤ B*k/q^2) :
    Integrable (fun z => mask S z * |dot h z.2.2|^12) (law m) ∧
    (∫ z,mask S z * |dot h z.2.2|^12 ∂law m) ≤
      (Nat.factorial 12:ℝ)*((exp (momentExponent c B L))^k+8)*(freq m).real S := by
  obtain ⟨i,b⟩ := moment_restricted cp cq bn ln base hh
  have f : (fun z : Vec m => S.indicator (1:Vec m → ℝ) z * |dot h z|^12) =
      S.indicator (fun z => |dot h z|^12) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have onex := integrable_const (μ:=N) (1:ℝ)
  have ix := (integrable_indicator_iff ms).mpr i
  have ih : Integrable (fun z => mask S z * |dot h z.2.2|^12) (law m) := by
    rw [←f] at ix
    simpa [mask] using onex.mul_prod (onex.mul_prod ix)
  refine ⟨ih,?_⟩
  rw [triple ih]
  simp only [mask,f,integral_indicator ms,integral_const,measureReal_univ_eq_one,one_smul]
  exact b

end HD44.Six.Counts.SparseRank.Tilt.Jet
