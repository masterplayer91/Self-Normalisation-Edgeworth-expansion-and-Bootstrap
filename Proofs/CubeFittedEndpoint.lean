import FixedPopulationCube
noncomputable section
namespace SelfNormalized.EmpiricalCube
open MeasureTheory ProbabilityTheory Real Set Finset
open PositiveScalar (normalRef normal_moment_24)
open scoped BigOperators

theorem gaussian_interval (t e:ℝ) (ep:0≤e) :
    normalRef.real (Icc (t-e) (t+e)) ≤ 2*e := by
  have bd (y:ℝ) : gaussianPDFReal 0 1 y ≤ 1 := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    have a: (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.two_le_pi])
    have b : Real.exp (-(y^2)/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    exact (mul_le_mul a b (exp_pos _).le (by norm_num)).trans_eq (one_mul _)
  have H := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=gaussianPDFReal 0 1)
    (s:=Icc (t-e) (t+e)) measure_Icc_lt_top
    (fun y _=>by simpa [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y)] using bd y)
  have pos : 0≤∫ y in Icc (t-e) (t+e),gaussianPDFReal 0 1 y := integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg pos,Real.volume_real_Icc_of_le (by linarith)] at H
  rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal pos]
  linarith

theorem normal_square_bad (h d:ℝ) (d0:0<d):
    normalRef.real {t:ℝ|d≤h^2*t^2} ≤ h^2/d := by
  have i : Integrable (fun u:ℝ=>u^2) normalRef := by
    by_contra hn;have f:=integral_undef hn;linarith [normal_moment_24.1]
  have v:=mul_meas_ge_le_integral_of_nonneg (μ:=normalRef) (f:=fun t:ℝ=>h^2*t^2)
    (ae_of_all _ fun t=>mul_nonneg (sq_nonneg h) (sq_nonneg t)) (i.const_mul _) d
  rw [integral_const_mul,normal_moment_24.1,mul_one] at v
  exact (le_div_iff₀ d0).mpr (by linarith only [v,mul_comm d (normalRef.real {t:ℝ|d≤h^2*t^2})])

theorem gaussian_cube_moving_endpoint {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {p:ℕ} (U:Ω→Fin p→ℝ) (mU:∀j, Measurable (fun z=>U z j)) (normal:∀j,μ.map (fun z=>U z j)=normalRef)
    (q:Ω→ℝ) (v:ℝ) (h L δ:ℝ) (lp:0≤L) (dp:0<δ)
    (lip:∀z, let D:=fun i k=>h^2*U z i*U z k
      ‖D‖≤δ → |q z-v|≤L*‖D‖) :
    let T:=1+|v|+L*δ
    |μ.real {z|∀j,|U z j|≤q z} -
      μ.real {z|∀j,|U z j|≤v}| ≤ (p:ℝ)*(1/δ+4*L*T^2)*h^2 := by
  classical
  intro T
  let e:=L*h^2*T^2
  let B:=fun j=>{z|δ≤h^2*(U z j)^2}
  let N:=fun j=>{z|U z j∈Icc (v-e) (v+e) ∪ Icc (-v-e) (-v+e)}
  let K:=⋃j,B j∪N j
  have e0:0≤e:=by dsimp [e];positivity
  have T0:0≤T:=by dsimp [T];positivity
  have vT:v≤T:=by dsimp [T];linarith [le_abs_self v,mul_nonneg lp dp.le]
  have sT:v+L*δ≤T:=by dsimp [T];linarith [le_abs_self v]
  have cb (j):μ.real (B j)≤h^2/δ:=by
    have me:MeasurableSet {t:ℝ|δ≤h^2*t^2}:=measurableSet_le measurable_const (by fun_prop)
    exact (congrArg ENNReal.toReal ((show MeasurePreserving (fun z=>U z j) μ normalRef from ⟨mU j,normal j⟩).measure_preimage me.nullMeasurableSet)).trans_le (normal_square_bad h δ dp)
  have cn (j):μ.real (N j)≤4*e:=by
    let H:=Icc (v-e) (v+e) ∪ Icc (-v-e) (-v+e)
    have me:MeasurableSet H:=measurableSet_Icc.union measurableSet_Icc
    have pf:MeasurePreserving (fun z=>U z j) μ normalRef:=⟨mU j,normal j⟩
    have b:= (measureReal_union_le (μ:=normalRef) (Icc (v-e) (v+e)) (Icc (-v-e) (-v+e))).trans
      (add_le_add (gaussian_interval v e e0) (gaussian_interval (-v) e e0))
    exact (congrArg ENNReal.toReal (pf.measure_preimage me.nullMeasurableSet)).trans_le (b.trans_eq (by ring))
  have cost:μ.real K≤(p:ℝ)*(1/δ+4*L*T^2)*h^2:=by
    refine (measureReal_iUnion_fintype_le (μ:=μ) (fun j=>B j∪N j)).trans ?_
    have sm:=sum_le_sum (s:=univ) (fun j _=>(measureReal_union_le (μ:=μ) (B j) (N j)).trans (add_le_add (cb j) (cn j)))
    apply sm.trans_eq
    simp [e];ring
  let A: Set Ω:={z|∀j,|U z j|≤q z}
  let F: Set Ω:={z|∀j,|U z j|≤v}
  have same (z) (safe:z∉K) : z∈A ↔ z∈F := by
    let D:=fun i k=>h^2*U z i*U z k
    have nb (j):h^2*(U z j)^2<δ:=lt_of_not_ge (fun hj=>safe (mem_iUnion.mpr ⟨j,Or.inl hj⟩))
    have dn:‖D‖≤δ:=by
      apply (pi_norm_le_iff_of_nonneg dp.le).mpr;intro j;apply (pi_norm_le_iff_of_nonneg dp.le).mpr;intro k
      rw [Real.norm_eq_abs];dsimp [D];apply abs_le.mpr
      constructor <;> nlinarith only [nb j,nb k,mul_nonneg (sq_nonneg h) (sq_nonneg (U z j-U z k)),mul_nonneg (sq_nonneg h) (sq_nonneg (U z j+U z k))]
    have mv:=lip z dn
    have cap:q z≤T:=by have b:=abs_le.mp (mv.trans (mul_le_mul_of_nonneg_left dn lp));linarith
    have mv' (bound:∀j,|U z j|≤T):|q z-v|≤e:=by
      have d:‖D‖≤h^2*T^2:=by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro j
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro k
        simp only [D,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg h)]
        rw [mul_assoc,pow_two T]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (bound j) (bound k) (abs_nonneg _) T0) (sq_nonneg _)
      apply mv.trans;dsimp only [e];rw [mul_assoc];exact mul_le_mul_of_nonneg_left d lp
    have avoid (j):|U z j|∉Icc (v-e) (v+e):=by
      intro atj;apply safe;apply mem_iUnion.mpr;refine ⟨j,Or.inr ?_⟩
      change _∈ _ ∪ _
      rcases le_total 0 (U z j) with pos|neg
      · exact Or.inl (by rwa [abs_of_nonneg pos] at atj)
      · rw [abs_of_nonpos neg] at atj
        exact Or.inr ⟨by linarith [atj.2],by linarith [atj.1]⟩
    change (∀j,|U z j|≤q z) ↔ ∀j,|U z j|≤v
    constructor
    · intro accepted j
      have dis:=abs_le.mp (mv' (fun k=>(accepted k).trans cap))
      by_contra! bad
      exact avoid j ⟨by linarith,by linarith [accepted j]⟩
    · intro accepted j
      have dis:=abs_le.mp (mv' (fun k=>(accepted k).trans vT))
      by_contra! bad
      exact avoid j ⟨by linarith,by linarith [accepted j]⟩
  have left:A⊆F∪K:=fun z hz=>by by_cases bad:z∈K;exact Or.inr bad;exact Or.inl ((same z bad).mp hz)
  have right:F⊆A∪K:=fun z hz=>by by_cases bad:z∈K;exact Or.inr bad;exact Or.inl ((same z bad).mpr hz)
  have l:μ.real A≤μ.real F+μ.real K:=(measureReal_mono left).trans (measureReal_union_le ..)
  have r:μ.real F≤μ.real A+μ.real K:=(measureReal_mono right).trans (measureReal_union_le ..)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Finite-sample Gaussian reference in ordinary symmetric coverage.
The covariance inside q uses the same numerator whose maximum is tested. -/
theorem gaussian_cube_fitted_endpoint {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {p:ℕ} (U:Ω→Fin p→ℝ) (mU:∀j, Measurable (fun z=>U z j)) (normal:∀j,μ.map (fun z=>U z j)=normalRef)
    (S:Fin p→Fin p→ℝ) (q:(Fin p→Fin p→ℝ)→ℝ) (h L δ:ℝ) (lp:0≤L) (dp:0<δ)
    (lip:∀D:Fin p→Fin p→ℝ,‖D‖≤δ → |q (S-D)-q S|≤L*‖D‖) :
    let T:=1+|q S|+L*δ
    |μ.real {z|∀j,|U z j|≤q (S-(fun i k=>h^2*U z i*U z k))} -
      μ.real {z|∀j,|U z j|≤q S}| ≤ (p:ℝ)*(1/δ+4*L*T^2)*h^2 := by
  exact gaussian_cube_moving_endpoint μ U mU normal _ _ h L δ lp dp
    (fun z=>lip (fun i k=>h^2*U z i*U z k))
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.gaussian_cube_fitted_endpoint
