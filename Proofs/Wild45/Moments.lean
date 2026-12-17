import Wild45.Integrals
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/- Shift envelope from the scalar sharpness argument of Section 3. -/
def gaussianAbsolute (q:ℝ) := ∫x:ℝ,|x|^q ∂N01
theorem gaussian_real_power {q:ℝ} (hq:0≤q) : Integrable (fun x:ℝ=>|x|^q) N01 := by
  have e (t:ℝ) : Integrable (fun x:ℝ=>Real.exp (t*x)) N01 := by
    by_contra hn
    have h := mgf_gaussianReal (X:=id) (p:=N01) (μ:=(0:ℝ)) (v:=(1:ℝ≥0)) (by simp) t
    simp [mgf,integral_undef hn] at h
    exact (Real.exp_ne_zero _) h.symm
  exact integrable_rpow_abs_of_integrable_exp_mul (X:=id) (t:=(1:ℝ)) one_ne_zero (e 1) (e (-1)) hq

private theorem shifted_envelope (x y:ℝ) {q σ:ℝ} (hq:0≤q) (hs:1≤σ) :
    |(x+y)/σ|^q≤(2:ℝ)^q*(|x|^q+|y|^q) := by
  let m:=max |x| |y|
  have mp : 0≤m := (abs_nonneg _).trans (le_max_left ..)
  have v : |(x+y)/σ|≤2*m := by
    rw [abs_div,abs_of_pos (by linarith:0<σ)]
    exact (div_le_self (abs_nonneg _) hs).trans ((abs_add_le ..).trans (by
      dsimp [m];linarith [le_max_left |x| |y|,le_max_right |x| |y|]))
  apply (Real.rpow_le_rpow (abs_nonneg _) v hq).trans
  rw [Real.mul_rpow (by norm_num) mp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |y| with h|h
  · simp only [m,max_eq_right h];linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · simp only [m,max_eq_left h];linarith [Real.rpow_nonneg (abs_nonneg y) q]

def sd (Q : RowLaw 1) := Real.sqrt (∫ z, z^2 ∂scalar Q)
def M (q : ℝ) (Q : RowLaw 1) := ∫ z, |z/sd Q|^q ∂scalar Q

theorem sd_range (hq : 2 ≤ q) {Q : RowLaw 1} (h : Q ∈ Family q) :
    1 ≤ sd Q ∧ sd Q ≤ 2 := by
  obtain ⟨A,r,r1,a1,r0,_,hr,rfl⟩ := h
  unfold sd
  rw [(second A r0 r1).2]
  have hl : A^2 ≤ A^q := by
    simpa using (Real.rpow_le_rpow_of_exponent_le a1 hq)
  have ht := (mul_le_mul_of_nonneg_left hl r0).trans hr
  constructor
  · simpa using sqrt_le_sqrt (show 1 ≤ 1+r*A^2 by nlinarith [mul_nonneg r0 (sq_nonneg A)])
  · exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)

theorem moment (hq : 2 ≤ q) {Q : RowLaw 1} (h : Q ∈ Family q) :
    Integrable (fun z => |z/sd Q|^q) (scalar Q) ∧
    M q Q ≤ (2:ℝ)^q * (gaussianAbsolute q + 1) := by
  have hs := (sd_range hq h).1
  obtain ⟨A,r,r1,a1,r0,_,hr,rfl⟩ := h
  let σ := sd (P A r r1)
  have qp : 0 < q := by linarith
  let f : ℝ → ℝ := fun z => |z/σ|^q
  have fm : Measurable f := by unfold f; fun_prop
  let g : ℝ → ℝ → ℝ := fun c z => (2:ℝ)^q * (|z|^q+|c|^q)
  have gi (c : ℝ) : Integrable (g c) N01 :=
    ((gaussian_real_power qp.le).add (integrable_const _)).const_mul _
  have fi (c : ℝ) : Integrable (fun z => f (z+c)) N01 := by
    refine Integrable.mono' (gi c)
      (fm.comp (by fun_prop : Measurable (fun z : ℝ => z+c))).aestronglyMeasurable ?_
    filter_upwards with z
    change ‖f (z+c)‖ ≤ g c z
    rw [Real.norm_of_nonneg (show 0 ≤ f (z+c) by unfold f; positivity)]
    exact shifted_envelope z c qp.le hs
  have ub (c : ℝ) : (∫ z, f (z+c) ∂N01) ≤ (2:ℝ)^q * (gaussianAbsolute q + |c|^q) := by
    refine (integral_mono (fi c) (gi c) (fun z => shifted_envelope z c qp.le hs)).trans ?_
    unfold g
    rw [integral_const_mul, integral_add (gaussian_real_power qp.le) (integrable_const _)]
    simp [gaussianAbsolute]
  have h0 := ub 0
  simp only [add_zero,abs_zero,Real.zero_rpow qp.ne'] at h0
  have m := mix A r0 r1 f fm fi
  refine ⟨m.1, m.2.trans_le ?_⟩
  simp only [smul_eq_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr r1))
    (mul_le_mul_of_nonneg_left (ub (-A)) (by positivity)))
    (mul_le_mul_of_nonneg_left (ub A) (by positivity))).trans ?_
  rw [abs_neg,abs_of_pos (show 0 < A by linarith)]
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2:ℝ)^q)]

end Wild45
#print axioms Wild45.sd_range
#print axioms Wild45.moment
