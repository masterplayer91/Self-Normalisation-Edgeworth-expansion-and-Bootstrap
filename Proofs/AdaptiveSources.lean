import AdaptiveMarkedLog
import AdaptiveCancellation
open MeasureTheory Real Filter
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Specification Experiments EndpointVariance
set_option maxHeartbeats 600000

private theorem positive_src {p} (P:RowLaw p) (j:Fin p) {τ α β:ℝ} (t:0≤τ):0<src P j τ α β:=by
  let u:=fun y:Vec p=>truncate τ (y j)
  have m:Measurable u:=by unfold u truncate;exact (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply _).abs measurable_const) measurable_const
  have bnd (y):|u y|≤τ:=by unfold u truncate;split_ifs <;> simp_all
  have mb:Measurable (fun y=>α*u y+β*(u y^2-1)) := (measurable_const.mul m).add (measurable_const.mul ((m.pow_const 2).sub measurable_const))
  apply integral_exp_pos
  apply (integrable_const (μ:=(P:Measure (Vec p))) (exp (|α| *τ+|β| *(τ^2+1)))).mono' mb.exp.aestronglyMeasurable
  apply ae_of_all;intro y
  change ‖exp (α*u y+β*(u y^2-1))‖≤exp _
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  have sq:=pow_le_pow_left₀ (abs_nonneg _) (bnd y) 2
  rw [sq_abs] at sq
  have bb:|u y^2-1|≤τ^2+1:=abs_le.mpr ⟨by nlinarith [sq_nonneg (u y),sq_nonneg τ],by linarith⟩
  have a:=mul_le_mul_of_nonneg_left (bnd y) (abs_nonneg α)
  have b:=mul_le_mul_of_nonneg_left bb (abs_nonneg β)
  apply add_le_add ((le_abs_self _).trans _) ((le_abs_self _).trans _) <;> simpa only [abs_mul] using ‹_›

private theorem cubic_bound {τ α β γ:ℝ} (t:0<τ) (a:|α| *τ≤1) (b:|β| *τ^2≤3):
    |(α*β+α^3/6)*γ|≤4*|γ|/τ^3:=by
  have ap:0≤|α| *τ:=mul_nonneg (abs_nonneg _) t.le
  have bp:0≤|β| *τ^2:=mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have m:=mul_le_mul a b bp zero_le_one
  have p:=pow_le_pow_left₀ ap a 3
  rw [mul_pow,one_pow] at p
  apply (le_div_iff₀ (pow_pos t _)).mpr
  rw [abs_mul]
  have comb:|α*β+α^3/6| *τ^3≤4:=by
    have ex:=abs_add_le (α*β) (α^3/6)
    rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num :(0:ℝ)<6)] at ex
    have v:=mul_le_mul_of_nonneg_right ex (pow_nonneg t.le 3)
    nlinarith only [v,m,p]
  nlinarith only [mul_le_mul_of_nonneg_right comb (abs_nonneg γ)]

/-- This is the second difference at *actual* population mgfs, for a clipped
coordinate under q moments. r,h only enter via the dimensionless source budgets. -/
theorem physical_sources {q M:ℝ} (hq:3≤q) (q4:q≤4) (M0:0≤M):
    ∃ C:ℝ,0<C ∧ ∀ᶠ τ:ℝ in atTop,∀ {p:ℕ} (P:RowLaw p) (j:Fin p) (k l:ℕ) (α β δ:ℝ),
      momentBound P q M → standardRows P → |α| *τ≤1 → |β| *τ^2≤1 → |δ| *τ^2≤2 →
      let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
      let e:=C*τ^(-q)
      let w:=4*|γ|/τ^3
      let N:=fun d=>blockFactor k l (src P j τ α (β+d)) (src P j τ α β) (α^2/2)
      ((k+l:ℕ):ℝ)*e≤1 → ((k+l:ℕ):ℝ)*w≤1 →
      N δ + N (-δ)-2*N 0 ≤ 4*(2*exp 1*(((k+l:ℕ):ℝ)*e)+(((k+l:ℕ):ℝ)*w)^2) ∧
      N δ ≤ 3+2*exp 1 ∧ N (-δ) ≤ 3+2*exp 1 :=by
  obtain ⟨C,cp,HC⟩:=rowlog hq q4 M0
  refine ⟨C,cp,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℝ)] with τ hc t1
  intro p P j k l α β δ mo st ab bb db γ e w N smallE smallW
  have t:0<τ:=by linarith
  let v:=(α*β+α^3/6)*γ
  let d:=α*δ*γ
  have z0:0<src P j τ α β:=positive_src P j t.le
  have zp:0<src P j τ α (β+δ):=positive_src P j t.le
  have zm:0<src P j τ α (β+ -δ):=positive_src P j t.le
  have bb0:|β| *τ^2≤3:=by linarith
  have bbp:|β+δ| *τ^2≤3:=by nlinarith only [mul_le_mul_of_nonneg_right (abs_add_le β δ) (sq_nonneg τ),bb,db]
  have bbm:|β+ -δ| *τ^2≤3:=by have h:=abs_add_le β (-δ);rw [abs_neg] at h;nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg τ),bb,db]
  have idp:(α*(β+δ)+α^3/6)*γ=v+d:=by dsimp [v,d];ring
  have idm:(α*(β+ -δ)+α^3/6)*γ=v-d:=by dsimp [v,d];ring
  have v0:=cubic_bound (γ:=γ) t ab bb0
  have vp:=cubic_bound (γ:=γ) t ab bbp
  have vm:=cubic_bound (γ:=γ) t ab bbm
  rw [idp] at vp;rw [idm] at vm
  have get (b:ℝ) (H:|b| *τ^2≤3): |log (src P j τ α b)-α^2/2-(α*b+α^3/6)*γ|≤e:=by
    rw [sub_sub];exact hc P j α b mo st ab H
  have base:=get β bb0
  have plus:=get (β+δ) bbp;rw [idp] at plus
  have minus:=get (β+ -δ) bbm;rw [idm] at minus
  have sym:=symmetric_blocks k l z0 zp zm base plus minus v0 vp vm smallE smallW
  have top:=block_linear k l z0 zp base plus v0 vp smallE smallW
  have bot:=block_linear k l z0 zm base minus v0 vm smallE smallW
  have sk (u:ℝ) (su:|u|≤w): (k:ℝ)*u+(l:ℝ)*v≤1:=by
    have o:=add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans su) (Nat.cast_nonneg k))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans v0) (Nat.cast_nonneg l))
    convert o.trans_eq _ |>.trans smallW using 1
    push_cast;ring
  have e1:=mul_le_mul_of_nonneg_left smallE (show 0≤2*exp 1 by positivity)
  have w0:0≤((k+l:ℕ):ℝ)*w:=by dsimp [w];positivity
  have w1:=pow_le_one₀ w0 smallW (n:=2)
  change |N δ-1-((k:ℝ)*(v+d)+(l:ℝ)*v)|≤2*exp 1*(((k+l:ℕ):ℝ)*e)+(((k+l:ℕ):ℝ)*w)^2 at top
  change |N (-δ)-1-((k:ℝ)*(v-d)+(l:ℝ)*v)|≤2*exp 1*(((k+l:ℕ):ℝ)*e)+(((k+l:ℕ):ℝ)*w)^2 at bot
  have eq:N 0=blockFactor k l (src P j τ α β) (src P j τ α β) (α^2/2):=by simp [N]
  refine ⟨?_,?_,?_⟩
  · rw [eq];exact sym
  · linarith only [(abs_le.mp top).2,sk (v+d) vp,e1,w1]
  · linarith only [(abs_le.mp bot).2,sk (v-d) vm,e1,w1]
end SelfNormalized.AdaptiveMarks
end
