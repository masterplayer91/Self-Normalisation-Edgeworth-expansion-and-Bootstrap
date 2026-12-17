import Wild45.Inversion
import Wild45.Numerator
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem refl_phi (u : ℝ) : Φ (-u) + Φ u = 1 := by
  have e := transformCDF .absolute u 0 (by simp)
  have eq : {z | coordScore Target.absolute (z+u) ≤ 0} = {-u} := by
    ext z
    simp [coordScore,eq_neg_iff_add_eq_zero]
  have nul : N01 {-u} = 0 :=
    gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0) ≠ 0) (measure_singleton _)
  rw [eq,measureReal_def,nul] at e
  simp only [ENNReal.toReal_zero,zero_sub,zero_add] at e
  linarith

theorem F_at_zero (u : ℝ) : F .absolute u 0 = 0 := by
  simp [F,tag]
  linarith [refl_phi u]

theorem C_at_zero (ν : ProbabilityMeasure ℝ) (u : ℝ) : C .absolute ν u 0 = 0 :=
  by simp [C,F_at_zero]

theorem base_attain (T : Target) (ap : 0 < a) (au : a < 1) : ∃ y,base T y = a := by
  cases T with
  | upper =>
    rcases lt_trichotomy a (1/2) with l|e|l
    · obtain ⟨t,_,eq⟩ := attain (a:=1-a) (by linarith) (by linarith)
      refine ⟨-t,?_⟩
      simp only [base,tag,zero_mul,add_zero]
      linarith [refl_phi t]
    · exact ⟨0, by simp [base,tag,median,e]⟩
    · obtain ⟨t,_,eq⟩ := attain l au
      exact ⟨t,by simp [base,tag,eq]⟩
  | absolute =>
    obtain ⟨t,_,eq⟩ := attain (a:=(1+a)/2) (by linarith) (by linarith)
    exact ⟨t,by simp only [base,tag,one_mul];linarith⟩

theorem base_abs_zero : base .absolute 0 = 0 := by norm_num [base,tag,median]

theorem Qpos (m : Weight ν) (u : ℝ) (hp : 0 < base .absolute t) :
    0 < Q .absolute ν u t := by
  apply (Cmono .absolute m u).lt_iff_lt.mp
  rwa [C_at_zero,C_Q .absolute m]

theorem fit_abs (ν : ProbabilityMeasure ℝ) (u : ℝ) (tp : 0 ≤ t) :
    fitCDF ν .absolute u t = C .absolute ν u t := by
  unfold fitCDF C
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp [shiftCDF,F,tag,tp]
  ring

theorem limitQ (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t) :
    limitCut ν T u (base T t) = Q T ν u t := by
  unfold limitCut Q
  congr 1
  ext y
  simp only [Set.mem_setOf_eq]
  cases T with
  | upper => simp [fitCDF,C,shiftCDF,F,tag]
  | absolute =>
    by_cases h : 0 ≤ y
    · rw [fit_abs ν u h]
    · have l := Cmono .absolute m u (lt_of_not_ge h)
      rw [C_at_zero] at l
      simp [fitCDF,shiftCDF,h,not_le.mpr hp,not_le.mpr (l.trans hp)]

theorem hH (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t) :
    h ν T u (base T t) = H T ν u t := by
  rw [h,limitQ T m u hp,H]
  cases T with
  | upper => simp [F,tag,shiftCDF]
  | absolute => simp [F,tag,shiftCDF,(Qpos m u hp).le];ring

theorem kK (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t) :
    k ν T u (base T t) = K T ν u t := by simp only [k,K,hH T m _ hp]

end Wild45
