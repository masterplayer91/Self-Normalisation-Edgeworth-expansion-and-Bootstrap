import BoundedComponent
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift

def flag {p:ℕ}(K:ℝ)(x:V p):ℝ:=if K<‖x‖ then 1 else 0
def win {p:ℕ}(K:ℝ)(x:V p):V p:=if K<‖x‖ then 0 else x
def phase {p k d}(F:Frame p k d)(t:V k)(x:V p):ℂ:=liftedPhase (features F) t x

theorem flag_meas {p:ℕ}(K:ℝ):Measurable (flag (p:=p) K):=measurable_const.ite (measurableSet_lt measurable_const measurable_id.norm) measurable_const
theorem win_meas {p:ℕ}(K:ℝ):Measurable (win (p:=p) K):=measurable_const.ite (measurableSet_lt measurable_const measurable_id.norm) measurable_id
theorem phase_meas {p k d}(F:Frame p k d)(t:V k):Measurable (phase F t):=by
  unfold phase liftedPhase features;simp only [MvPolynomial.eval_monomial,one_mul,Finsupp.prod];fun_prop
theorem unitPhase {p k d}(F:Frame p k d)(t:V k)(y:V p):‖phase F t y‖=1:=Complex.norm_exp_ofReal_mul_I _

theorem win_mean {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {p k d:ℕ}(F:Frame p k d)(Y:Ω→V p)(ym:Measurable Y)(K:ℝ)(t:V k):
    ‖∫y,phase F t (win K (Y y)) ∂μ‖ ≤ ‖∫y,phase F t (Y y) ∂μ‖+2*(∫y,flag K (Y y) ∂μ):=by
  let f:=fun y=>phase F t (win K (Y y))
  let g:=fun y=>phase F t (Y y)
  let m:=fun y=>flag K (Y y)
  have m1(y):m y≤1:=by simp only [m,flag];split <;>norm_num
  have m0(y):0≤m y:=by simp only [m,flag];split <;>norm_num
  have im:Integrable m μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' ((flag_meas K).comp ym).aestronglyMeasurable
    (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs,abs_of_nonneg (m0 y)] using m1 y)
  have iff:Integrable f μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' ((phase_meas F t).comp ((win_meas K).comp ym)).aestronglyMeasurable (ae_of_all _ fun _=>(unitPhase ..).le)
  have ig:Integrable g μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' ((phase_meas F t).comp ym).aestronglyMeasurable (ae_of_all _ fun _=>(unitPhase ..).le)
  have dom(y):‖f y-g y‖≤2*m y:=by
    dsimp only [f,g,m,win,flag]
    split
    · exact (norm_sub_le ..).trans (by norm_num [unitPhase])
    · simp
  have est:=norm_integral_le_of_norm_le (μ:=μ) (f:=fun y=>f y-g y) (im.const_mul 2) (ae_of_all _ dom)
  rw [integral_sub iff ig,integral_const_mul] at est
  have h:=norm_add_le ((∫y,f y ∂μ)-(∫y,g y ∂μ)) (∫y,g y ∂μ)
  rw [sub_add_cancel] at h
  exact h.trans (by dsimp only [f,g,m] at *;linarith)

def kept {p k d n}(F:Frame p k d)(K:ℝ)(z:Fin n→V p)(t:V k)(m:V p):ℂ:=
  cutAvg (fun i=>flag K (z i)) (fun i=>phase F t (z i+m))

theorem kept_win {p k d n}(F:Frame p k d)(K:ℝ)(np:0<n)(z:Fin n→V p)(t:V k)(m:V p)
    (small:markFrac (fun i=>flag K (z i))<1):
    ‖kept F K z t m‖≤‖EmpiricalFrequency.average (phase F t) (fun i=>win K (z i)+m)‖+
      2*markFrac (fun i=>flag K (z i)):=by
  have h:=normalize_kept np (fun i=>flag K (z i)) (fun i=>by simp [flag];split <;>norm_num) (fun i=>by dsimp only [flag];split <;> norm_num)
    (fun i=>phase F t (z i+m)) (fun _=>(unitPhase ..).le) (phase F t m) (unitPhase ..).le small
  apply h.trans_eq
  congr 2
  unfold EmpiricalFrequency.average
  congr 1;apply sum_congr rfl;intro i _
  simp only [flag,win,id_eq]
  split <;>simp

end SelfNormalized.TrueBoundedComponent
