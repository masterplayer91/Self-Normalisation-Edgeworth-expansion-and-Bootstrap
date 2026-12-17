import FiniteCalibration
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification

/-- Bracketing the exact double-bootstrap calibration, including the
infimum convention at left-open empirical rank jumps. -/
theorem actual_calibration_bracket {n p:ℕ}[NeZero n][NeZero p](x:Rows n p)
    (target:Target){η a lo hi:ℝ}(ep:0<η)(loI:lo∈Icc (η/2) (1-η/2))(hiI:hi∈Icc (η/2) (1-η/2))
    (lt:outerCoverage empirical target x lo<a)(ge:a≤outerCoverage empirical target x hi):
    lo≤calibratedLevel empirical target x η a ∧ calibratedLevel empirical target x η a≤hi:=by
  classical
  let S:={u∈Icc (η/2) (1-η/2)|a≤outerCoverage empirical target x u}
  have hn:S.Nonempty:=⟨hi,hiI,ge⟩
  have eq:calibratedLevel empirical target x η a=sInf S:=by
    change (if S.Nonempty then sInf S else 1-η/2)=sInf S
    exact if_pos hn
  rw [eq]
  refine ⟨le_csInf hn ?_,csInf_le ⟨η/2,fun b hb=>hb.1.1⟩ ⟨hiI,ge⟩⟩
  intro t ht
  by_cases ok:lo≤t
  · exact ok
  have h:t<lo:=lt_of_not_ge ok
  have ti:=ht.1
  have m1:=empirical_calibration_curve target x (half_pos ep |>.trans_le ti.1) (by linarith only [ti.2,ep])
  have m2:=empirical_calibration_curve target x (half_pos ep |>.trans_le loI.1) (by linarith only [loI.2,ep])
  have mono:outerCoverage empirical target x t≤outerCoverage empirical target x lo:=by
    rw [m1,m2];exact freq_mono fun _ h'=>h'.trans h
  exact False.elim ((not_le_of_gt lt) (ht.2.trans mono))

/-- A single numerical tolerance chosen before observing any empirical
parent controls both its conditional fourth-moment price and its scaled
third moments. -/
theorem quartic_tolerance {η C R:ℝ}(ep:0<η)(cp:0≤C)(rp:0≤R):
    ∃δ:ℝ,0<δ ∧ ∀{s e:ℝ},0≤s→0<e→e≤δ→s^2≤e→
    e≤1 ∧ s≤1 ∧ C*s≤1/4 ∧ C*s+R*e≤η/2:=by
  let t:=min 1 (min ((4*(C+1))⁻¹) (η/(2*(C+R+1))))
  have tp:0<t:=by dsimp [t];positivity
  have t1:t≤1:=min_le_left ..
  have t2:t≤(4*(C+1))⁻¹:=(min_le_right ..).trans (min_le_left ..)
  have t3:t≤η/(2*(C+R+1)):=(min_le_right ..).trans (min_le_right ..)
  have tt:t^2≤t:=by nlinarith only [mul_le_mul_of_nonneg_left t1 tp.le]
  refine ⟨t^2,by positivity,?_⟩
  intro s e sn en et sq
  have se:s≤t:=(sq_le_sq₀ sn tp.le).1 (sq.trans et)
  have ce:e≤t:=et.trans tt
  have h1:t*(4*(C+1))≤1:=by rw [inv_eq_one_div] at t2;exact (le_div_iff₀ (by positivity)).1 t2
  have h2:t*(2*(C+R+1))≤η:=(le_div_iff₀ (by positivity)).1 t3
  refine ⟨ce.trans t1,se.trans t1,?_,?_⟩
  · nlinarith only [h1,mul_le_mul_of_nonneg_left se cp,tp.le]
  · nlinarith only [h2,mul_le_mul_of_nonneg_left se cp,mul_le_mul_of_nonneg_left ce rp,tp.le]

/-- Inversion of the empirical outer coverage curve using its fitted cubic
bias. The resulting statement concerns the actual cutoff algorithm. Only
the central interval enlarged by a factor of two is needed. -/
theorem fitted_calibration_level {n p:ℕ}[NeZero n][NeZero p](x:Rows n p)(target:Target)
    {η a C J s e:ℝ}(ep:0<η)(ac:a∈Icc η (1-η))(cn:0≤C)(jn:0≤J)(sn:0≤s)(en:0<e)
    (sq:s^2≤e)(small:C*s≤1/4)(margin:C*s+2*(J+C^2+1)*e≤η/2)
    (B:ℝ→ℝ)(b0:|B a|≤C*s)
    (lip:∀b∈Icc (η/2) (1-η/2),|B b-B a|≤C*s*|b-a|)
    (curve:∀b∈Icc (η/2) (1-η/2),|outerCoverage empirical target x b-(b+B b)|≤J*e):
    |calibratedLevel empirical target x η a-a+B a|≤2*(J+C^2+1)*e:=by
  let R:=2*(J+C^2+1)
  have rp:0<R:=by dsimp [R];positivity
  let lo:=a-B a-R*e;let hi:=a-B a+R*e
  have bh:=abs_le.mp b0
  have re:0≤R*e:=mul_nonneg rp.le en.le
  have li:lo∈Icc (η/2) (1-η/2):=by
    change C*s+R*e≤η/2 at margin
    constructor <;> dsimp only [lo] <;> linarith only [bh.1,bh.2,margin,re,ac.1,ac.2]
  have ui:hi∈Icc (η/2) (1-η/2):=by
    change C*s+R*e≤η/2 at margin
    constructor <;> dsimp only [hi] <;> linarith only [bh.1,bh.2,margin,re,ac.1,ac.2]
  have bound(b:ℝ)(bI:b∈Icc (η/2) (1-η/2))(d:|b-a|≤C*s+R*e):
      |B b-B a|≤C^2*e+R*e/4:=by
    apply (lip b bI).trans ((mul_le_mul_of_nonneg_left d (mul_nonneg cn sn)).trans _)
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg C),mul_le_mul_of_nonneg_right small re]
  have d1:|lo-a|≤C*s+R*e:=by
    rw [abs_le];constructor <;>dsimp [lo] <;> linarith only [bh.1,bh.2,re]
  have d2:|hi-a|≤C*s+R*e:=by
    rw [abs_le];constructor <;>dsimp [hi] <;> linarith only [bh.1,bh.2,re]
  have lv:outerCoverage empirical target x lo<a:=by
    have u:=(abs_le.mp (bound lo li d1)).2
    have k:=(abs_le.mp (curve lo li)).2
    dsimp only [lo,R] at u k ⊢
    nlinarith only [u,k,en,mul_nonneg jn en.le,mul_nonneg (sq_nonneg C) en.le]
  have hv:a≤outerCoverage empirical target x hi:=by
    have u:=(abs_le.mp (bound hi ui d2)).1
    have k:=(abs_le.mp (curve hi ui)).1
    dsimp only [hi,R] at u k ⊢
    nlinarith only [u,k,en,mul_nonneg jn en.le,mul_nonneg (sq_nonneg C) en.le]
  obtain ⟨sl,su⟩:=actual_calibration_bracket x target ep li ui lv hv
  change |_-a+B a|≤R*e
  dsimp only [lo] at sl;dsimp only [hi] at su
  rw [abs_le];constructor <;>linarith
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.fitted_calibration_level
