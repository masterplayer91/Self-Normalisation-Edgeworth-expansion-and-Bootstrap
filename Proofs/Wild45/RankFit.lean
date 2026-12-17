import Wild45.Ordinary
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem baseG (s : ℝ) (sp : 0 < s) : base .absolute s = G s :=
  base_level .absolute sp

theorem baseG_pos (sp : 0 < s) : 0 < base .absolute s :=
  base_abs_zero.symm.trans_lt (base_mono .absolute sp)
theorem baseG_lt (s : ℝ) : base .absolute s < 1 := by
  have h : Φ s < 1 := (normal_strict (show s < s+1 by linarith)).trans_le
    (show Φ (s+1) ≤ 1 from measureReal_le_one (μ:=N01) (s:=Set.Iic _))
  simp only [base,tag,one_mul]
  linarith

theorem score_base (u : ℝ) (sp : 0 < s) :
    scoreCDF u (base .absolute s) = F .absolute u s := by
  unfold scoreCDF
  rw [if_neg (not_le.mpr (baseG_pos sp)),if_neg (not_le.mpr (baseG_lt s))]
  obtain ⟨y,yp,eq,h⟩ := rank_for_level (baseG_pos sp) (baseG_lt s)
  have e := G_strict.injOn yp.le sp.le (eq.trans (baseG s sp))
  rw [h,e]
  simp [shiftCDF,F,tag,sp.le];ring

def fitRank (ν : ProbabilityMeasure ℝ) (u b : ℝ) :=
  ∫ w, scoreCDF (w*u) b ∂(ν:Measure ℝ)
theorem fitRank_base (ν : ProbabilityMeasure ℝ) (u : ℝ) (sp : 0 < s) :
    fitRank ν u (base .absolute s) = C .absolute ν u s := by
  simp only [fitRank,C,score_base _ sp]

theorem rank_cut_eq (m : Weight ν) (u : ℝ) (tp : 0 < t) :
    rankLimitCut ν u (base .absolute t) = base .absolute (Q .absolute ν u t) := by
  let s := Q .absolute ν u t
  have sp : 0 < s := Qpos m u (baseG_pos tp)
  have eq : fitRank ν u (base .absolute s) = base .absolute t :=
    (fitRank_base ν u sp).trans (C_Q .absolute m u t)
  change sInf {b | base .absolute t ≤ fitRank ν u b} = _
  refine IsLeast.csInf_eq ⟨eq.ge,?_⟩
  intro b hb
  change base .absolute t ≤ fitRank ν u b at hb
  by_cases bp : 0 < b
  · by_cases bu : b < 1
    · obtain ⟨y,hy⟩ := base_attain .absolute bp bu
      have yp := (base_mono .absolute).lt_iff_lt.mp
        (base_abs_zero.trans_lt (bp.trans_eq hy.symm))
      rw [←hy,fitRank_base _ _ yp] at hb
      exact ((base_mono .absolute).monotone
        ((Cmono .absolute m u).le_iff_le.mp ((C_Q .absolute m u t).trans_le hb))).trans_eq hy
    · exact (baseG_lt s).le.trans (le_of_not_gt bu)
  · have e : fitRank ν u b = 0 := by simp [fitRank,scoreCDF,le_of_not_gt bp]
    exact False.elim (not_le.mpr (baseG_pos tp) (hb.trans_eq e))

theorem F6 (u t : ℝ) : F .absolute u t =
    base .absolute t + 2*A4 t*u^4 + sixth .absolute u t*u^6 := by
  rw [Fexp]
  simp only [linearTerm,cubic,quartic,tag]
  ring
theorem C6 (m : Weight ν) (u t : ℝ) : C .absolute ν u t =
    base .absolute t + 2*A4 t*raw ν 4*u^4 + wm ν 6 (sixth .absolute) u t*u^6 := by
  have i : Integrable (fun w => sixth .absolute (w*u) t*w^6) (ν : Measure ℝ) := m.int ((pullW _ (sixth_cont .absolute) u t).mul (continuous_id.pow 6))
  have eq (w : ℝ) : F .absolute (w*u) t = base .absolute t + 2*A4 t*w^4*u^4 +
      sixth .absolute (w*u) t*w^6*u^6 := by rw [F6];ring
  unfold C
  simp_rw [eq]
  rw [integral_add (m.int (f:=fun w => base .absolute t + 2*A4 t*w^4*u^4) (by fun_prop))
      (i.mul_const _),integral_add (integrable_const _)
      (m.int (f:=fun w => 2*A4 t*w^4*u^4) (by fun_prop)), integral_mul_const,
      integral_const_mul,integral_mul_const]
  simp [wm,raw]
theorem s0 (t : ℝ) : sixth .absolute 0 t = L6 t := by
  simp only [sixth,curveR_zero,tag,neg_zero];ring
def diffA4 (t : ℝ) := ((3*t^2-3)*pdf t + t*(t^2-3)*(-t*pdf t))/12
def rA := ratio .absolute A4 diffA4
theorem ra_cont : Continuous (fun p : ℝ × ℝ => rA p.1 p.2) := by
  apply r_cont
  · intro s
    unfold A4 diffA4
    convert ((((hasDerivAt_id' s).mul (((hasDerivAt_id' s).pow 2).sub_const 3)).mul
      (pdf_derivative s)).div_const 12) using 1 <;> simp <;> ring
  · have := pdf_cont
    unfold diffA4;fun_prop

end Wild45
