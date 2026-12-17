import SelfNormalized.Section829Analyze

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {g f:Mode n p} {j:ℕ}

/-- A class of data dependent multipliers with explicit control on the
realized sample moments. -/
structure Amp (h:Rows n p→ℝ) (L:ℝ):Prop where
  bd : ∀x,|h x|≤L
  lip : ∀x y,|h x-h y|≤L*‖nonlin x-nonlin y‖

omit [NeZero n] [NeZero p] in
theorem Amp.meas {h:Rows n p→ℝ} (a:Amp h L) (ln:0≤L):Measurable h:=by
  have cont:Continuous (nonlin (p:=p) (n:=n)):=by
    apply continuous_pi
    intro j
    unfold nonlin
    by_cases k:j∈degreeSlots p 1
    · simp only [if_pos k];exact continuous_const
    simp only [if_neg k]
    unfold rawFeature
    fun_prop
  have l:Continuous h:=by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have c:Filter.Tendsto (fun y=>L*‖nonlin y-nonlin x‖) (nhds x) (nhds 0):=by
      simpa using ((cont.continuousAt (x:=x)).sub_const (nonlin x)).norm.const_mul L
    exact squeeze_zero (fun _=>norm_nonneg _) (fun y=>by
      rw [Real.norm_eq_abs];exact a.lip y x) c
  exact l.measurable

omit [NeZero n] [NeZero p] in
theorem BandMode.increase (d:BandMode g i) (nn:1≤(n:ℝ)) (le:i≤j):BandMode g j:=by
  have e:=(pow_le_pow_right₀ nn le)
  refine ⟨d.meas,d.stop,fun z=>⟨fun x=>((d.lip z).bd x).trans e,fun x h=>
    (d.lip z).far x (e.trans_lt h),?_⟩⟩
  exact fun x y=>((d.lip z).lip x y).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

omit [NeZero n] [NeZero p] in
theorem BandMode.sub (h:BandMode g i) (d:BandMode f i) (nn:2≤(n:ℝ)):
    BandMode (g-f) (i+1):=by
  have le:(n:ℝ)^i+n^i≤(n:ℝ)^(i+1):=by
    rw [pow_succ,←two_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left nn (by positivity)
  refine ⟨h.meas.sub d.meas,fun z hz x=>by simp [h.stop z hz x,d.stop z hz x],?_⟩
  intro z
  constructor
  · intro x; exact (norm_sub_le ..).trans ((add_le_add ((h.lip z).bd x) ((d.lip z).bd x)).trans le)
  · intro x hx
    have q:(n:ℝ)^i<‖nonlin x‖:=(le_add_of_nonneg_right (by positivity)).trans_lt (le.trans_lt hx)
    simp [(h.lip z).far x q,(d.lip z).far x q]
  intro x y
  simp only [Pi.sub_apply,sub_sub_sub_comm (g z x) (f z x)]
  refine (norm_sub_le ..).trans ((add_le_add ((h.lip z).lip x y) ((d.lip z).lip x y)).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

def times (h:Rows n p→ℝ) (g:Mode n p):Mode n p:=fun z x=>(h x:ℂ)*g z x
omit [NeZero n] [NeZero p] in
theorem BandMode.times (d:BandMode g i) {h:Rows n p→ℝ} (a:Amp h (n:ℝ)) (nn:2≤(n:ℝ)):
    BandMode (Pop.times h g) (i+2):=by
  have le:(n:ℝ)*n^i+n*n^i≤(n:ℝ)^(i+2):=by
    rw [←two_mul,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*(n:ℝ)≤n^2 by nlinarith)
      (show 0≤(n:ℝ)^i by positivity)]
  have m:Measurable (fun y:Rows n p×NumSpace p=>h y.1):=(a.meas (by positivity)).comp measurable_fst
  refine ⟨(Complex.continuous_ofReal.measurable.comp m).mul d.meas,fun z hz x=>by
    simp [Pop.times,d.stop z hz x],?_⟩
  intro z
  have budget: (n:ℝ)*n^i≤(n:ℝ)^(i+2):=(le_add_of_nonneg_right (by positivity)).trans le
  refine ⟨fun x=>?_,fun x hx=>?_,fun x y=>?_⟩
  · rw [Pop.times,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (a.bd x) ((d.lip z).bd x) (norm_nonneg _) (by positivity)).trans budget
  · have q: (n:ℝ)^i<‖nonlin x‖:=(pow_le_pow_right₀ (by linarith:1≤(n:ℝ))
        (show i ≤ i + 2 by omega)).trans_lt hx
    simp [Pop.times,(d.lip z).far x q]
  · have s:Pop.times h g z x-Pop.times h g z y=
        (h x:ℂ)*(g z x-g z y)+↑(h x-h y)*g z y:=by unfold Pop.times;push_cast;ring
    rw [s]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul (a.bd x) ((d.lip z).lip x y) (norm_nonneg _) (by positivity))
      (mul_le_mul (a.lip x y) ((d.lip z).bd y) (norm_nonneg _) (by positivity))).trans ?_
    exact le_trans (by apply le_of_eq;ring)
      (mul_le_mul_of_nonneg_right le (norm_nonneg (nonlin x-nonlin y)))

#print axioms BandMode.times

end SelfNormalized.TwoRunBounds.Pop
end
