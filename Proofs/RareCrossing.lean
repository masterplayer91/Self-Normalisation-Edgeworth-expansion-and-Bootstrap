import RareScaleConvergence
noncomputable section
namespace SelfNormalized.RareScale
open MeasureTheory Filter Real Set
open scoped Topology
variable {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] {μ:∀n,Measure (Ω n)} [∀n,IsProbabilityMeasure (μ n)]
variable {q:ℕ→ℝ}

theorem crossing (qq:∀n,0<q n) (U D:∀n,Ω n→ℝ) {d:ℝ}
    (hd:converges μ q D d)
    (h:∀c:ℝ,Tendsto (fun n=>(μ n).real {ω|c<U n ω}/q n) atTop (𝓝 (exp (-c)))) :
    Tendsto (fun n=>(μ n).real {ω|D n ω<U n ω}/q n) atTop (𝓝 (exp (-d))) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    let y := max ((exp (-d))/2) ((b+exp (-d))/2)
    have ep:=exp_pos (-d)
    have by':b<y:=lt_of_lt_of_le (show b<(b+exp (-d))/2 by linarith) (le_max_right ..)
    have yp:0<y:=lt_of_lt_of_le (show 0<exp (-d)/2 by positivity) (le_max_left ..)
    have ye:y<exp (-d):=max_lt (by linarith) (by linarith)
    let c := -log y
    have dc:d<c:=by have hy:=log_lt_log yp ye;rw [log_exp] at hy;dsimp [c];linarith
    have bad:=hd (Iio c) (Iio_mem_nhds dc)
    have lim:=(h c).sub bad
    simp only [c,neg_neg,exp_log yp,sub_zero] at lim
    filter_upwards [lim.eventually_const_lt by'] with n hn
    have sub : {ω|c<U n ω} ⊆ {ω|D n ω<U n ω}∪{ω|D n ω∉Iio c}:=by
      intro ω hh
      by_cases out:D n ω<c
      · exact Or.inl (out.trans hh)
      · exact Or.inr out
    have mon := (measureReal_mono (μ:=μ n) sub).trans (measureReal_union_le ..)
    have up:=div_le_div_of_nonneg_right mon (qq n).le
    rw [add_div] at up
    exact lt_of_lt_of_le hn (sub_le_iff_le_add.mpr up)
  · intro b hb
    let y:=(b+exp (-d))/2
    have ey:exp (-d)<y:=by dsimp [y];linarith
    have yb:y<b:=by dsimp [y];linarith
    have yp:0<y:=(exp_pos _).trans ey
    let c:=-log y
    have cd:c<d:=by have hy:=log_lt_log (exp_pos _) ey;rw [log_exp] at hy;dsimp [c];linarith
    have bad:=hd (Ioi c) (Ioi_mem_nhds cd)
    have lim:=(h c).add bad
    simp only [c,neg_neg,exp_log yp,add_zero] at lim
    filter_upwards [lim.eventually_lt_const yb] with n hn
    have sub : {ω|D n ω<U n ω} ⊆ {ω|c<U n ω}∪{ω|D n ω∉Ioi c}:=by
      intro ω hh;by_cases ins:c<D n ω
      · exact Or.inl (ins.trans hh)
      · exact Or.inr ins
    have mon:=(measureReal_mono (μ:=μ n) sub).trans (measureReal_union_le ..)
    have up:=div_le_div_of_nonneg_right mon (qq n).le
    rw [add_div] at up
    exact lt_of_le_of_lt up hn
end SelfNormalized.RareScale
#print axioms SelfNormalized.RareScale.crossing
