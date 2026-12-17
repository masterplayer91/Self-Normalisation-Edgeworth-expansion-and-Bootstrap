import Wild45.RankFit
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

def sixthFit (ν : ProbabilityMeasure ℝ) (t u : ℝ) :=
  let y := Q .absolute ν u t
  let g := wm ν 6 (sixth .absolute) u y
  g - 2*raw ν 4*rA y t*(2*A4 y*raw ν 4 + g*u^2)*u^2

theorem sf_cont (m : Weight ν) (t : ℝ) : Continuous (sixthFit ν t) := by
  have j := pull _ (Qcont .absolute m) continuous_id (continuous_const (y:=t))
  have c := pull _ (wm_cont m 6 (sixth_cont .absolute)) continuous_id j
  have d := pull _ ra_cont j (continuous_const (y:=t))
  have l := ac4.comp j
  exact c.sub ((((continuous_const.mul d).mul (((continuous_const.mul l).mul continuous_const).add
    (c.mul (continuous_id.pow 2))))).mul (continuous_id.pow 2))

theorem sf0 (m : Weight ν) (t : ℝ) : sixthFit ν t 0 = L6 t * raw ν 6 := by
  simp only [sixthFit,Qzero .absolute m,wm_zero,s0]
  ring

theorem sf_eq (m : Weight ν) (u t : ℝ) :
    base .absolute (Q .absolute ν u t) = base .absolute t -
      2*A4 t*raw ν 4*u^4 - sixthFit ν t u*u^6 := by
  let y := Q .absolute ν u t
  let g := wm ν 6 (sixth .absolute) u y
  have e : base .absolute y + 2*A4 y *raw ν 4*u^4 + g*u^6 = base .absolute t :=
    (C6 m u y).symm.trans (C_Q .absolute m u t)
  have k : A4 y - A4 t = rA y t*(base .absolute y-base .absolute t) :=
    ratio_eq .absolute _ _ y t
  rw [show base .absolute y - base .absolute t = -(2*A4 y *raw ν 4*u^4 + g*u^6) by linarith] at k
  change base .absolute y = base .absolute t - 2*A4 t*raw ν 4*u^4 -
    (g-2*raw ν 4*rA y t*(2*A4 y*raw ν 4+g*u^2)*u^2)*u^6
  linear_combination e - 2*raw ν 4*u^4*k

def blend (t u : ℝ) := combine (sixthFit W₁ t u) (sixthFit W₂ t u)
def targetRank (t u : ℝ) := base .absolute t - 2*A4 t*u^4 - blend t u*u^6
theorem blend_cont (t : ℝ) : Continuous (blend t) :=
  ((continuous_const.mul (sf_cont weight1 t)).sub
    (continuous_const.mul (sf_cont weight2 t))).div_const _
theorem blend_zero (t : ℝ) : blend t 0 = L6 t * (-275/21) := by
  obtain ⟨_,_,e,f⟩ := actual_moments
  rw [blend, sf0 weight1,sf0 weight2,e,f]
  unfold combine;ring
theorem target_cont (t : ℝ) : Continuous (targetRank t) := by
  have := blend_cont t
  unfold targetRank;fun_prop
theorem target_zero (t : ℝ) : targetRank t 0 = base .absolute t := by simp [targetRank]

theorem target_eq (u : ℝ) (tp : 0 < t) :
    combine (rankLimitCut W₁ u (base .absolute t)) (rankLimitCut W₂ u (base .absolute t)) =
      targetRank t u := by
  obtain ⟨e,f,_⟩ := actual_moments
  rw [rank_cut_eq weight1 u tp,rank_cut_eq weight2 u tp,sf_eq weight1,sf_eq weight2,e,f]
  unfold targetRank blend combine;ring

end Wild45
