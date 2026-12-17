import PopulationResults
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments MeasureTheory Real Finset CutProjection RowCoefficient RetainedJoin PopulationAssembly
open scoped BigOperators Matrix

theorem marginalMomentLower {p} (P:RowLaw p) {r q M:ℝ} (r0:0≤r) (rq:r≤q)
    (hm:momentBound P q M):momentBound P r (1+M):=by
  intro i
  have bd (x:Vec p): |x i|^r≤1+|x i|^q:=by
    by_cases h:1≤|x i|
    · linarith [rpow_le_rpow_of_exponent_le h rq]
    · linarith [rpow_le_one (abs_nonneg _) (le_of_not_ge h) r0,rpow_nonneg (abs_nonneg (x i)) q]
  have im : Integrable (fun x:Vec p=>|x i|^r) (P:Measure _) :=
    ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1).mono'
      (((measurable_pi_apply i).abs.pow_const r).aestronglyMeasurable)
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)];exact bd x)
  refine ⟨im,?_⟩
  have h:=integral_mono im ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1) bd
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hm i).1,integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h.trans (add_le_add_left (hm i).2 _)

private theorem marginExp {u r q:ℝ} (u0:0≤u)(rp:0≤r)(qr:q<r):
    (1+r*u)^(r+1)≤(1+r/((r-q)/(r+1)))^(r+1)*exp ((r-q)*u):=by
  let a:=(r-q)/(r+1)
  have a0:0<a:=by dsimp [a];exact div_pos (sub_pos.mpr qr) (by linarith)
  have ea:1≤exp (a*u):=one_le_exp (by positivity)
  have et:a*u≤exp (a*u):=by linarith only [add_one_le_exp (a*u)]
  have rt:r*u≤(r/a)*exp (a*u):=by
    calc _=(r/a)*(a*u):=by field_simp;ring
         _≤_:=by gcongr
  have pre:1+r*u≤(1+r/a)*exp (a*u):=by nlinarith only [ea,rt]
  calc _≤((1+r/a)*exp (a*u))^(r+1):=rpow_le_rpow (by positivity) pre (by positivity)
       _=_:=by rw [mul_rpow (by positivity) (exp_pos _).le,←exp_mul,(show a*u*(r+1)=(r-q)*u by dsimp [a];field_simp)]

theorem marginScales (s:ℕ) {r q:ℝ} (rp:0≤r) (qr:q<r) :
    ∃C:ℝ,1≤C ∧ ∀{n p:ℕ},0<n→0<p→wScale n p≤1→
    tailScale n p r*(cutoffScale s n p r)^(r+1)≤C*tailScale n p q:=by
  let C:=(1+r/((r-q)/(r+1)))^(r+1)
  have ar:0<(r-q)/(r+1):=div_pos (sub_pos.mpr qr) (by linarith)
  have C1:1≤C:=one_le_rpow (by linarith [div_nonneg rp ar.le]) (by positivity)
  refine ⟨C,C1,?_⟩
  intro n p hn hp ws
  let x:=paperX n p
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have ep:0<ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have xp:0<x:=div_pos (sqrt_pos.mpr ep) (sqrt_pos.mpr np)
  have ws':(n:ℝ)*x^3≤1:=(population_cubic_identity hn hp).le.trans ws
  have x1:x≤1:=by
    by_contra h
    have hh:1<x^3:=one_lt_pow₀ (lt_of_not_ge h) (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right n1 (pow_nonneg xp.le 3),hh,ws']
  let u:= -log x
  have u0:0≤u:=neg_nonneg.mpr (log_nonpos xp.le x1)
  have wp:0≤wScale n p:=(population_cubic_identity hn hp) ▸ (by positivity : 0≤(n:ℝ)*(paperX n p)^3)
  have br:=population_tail_identity hn hp r
  have rr:0<tailScale n p r+(wScale n p)^s:=by rw [←br];positivity
  have lo:x^r≤tailScale n p r+(wScale n p)^s:=by
    rw [←br];nlinarith only [mul_le_mul_of_nonneg_right n1 (rpow_nonneg xp.le r),pow_nonneg wp s]
  have d:cutoffScale s n p r≤1+r*u:=by
    unfold cutoffScale
    apply add_le_add_left
    have g:=log_le_log (inv_pos.mpr rr) (inv_anti₀ (rpow_pos_of_pos xp r) lo)
    rw [log_inv (x^r),log_rpow xp] at g
    apply max_le (mul_nonneg rp u0)
    calc log (tailScale n p r+wScale n p^s)⁻¹≤ - (r*log x):=g
         _=r*u:=by dsimp [u];ring
  have d0:0≤cutoffScale s n p r:=by unfold cutoffScale;linarith [le_max_left (0:ℝ) (log (tailScale n p r + wScale n p^s)⁻¹)]
  have de:= (rpow_le_rpow d0 d (by positivity : 0≤r+1)).trans (marginExp u0 rp qr)
  have cancel:x^r*exp ((r-q)*u)=x^q:=by
    rw [rpow_def_of_pos xp,rpow_def_of_pos xp,←exp_add];congr 1;dsimp [u];ring
  rw [←population_tail_identity hn hp r,←population_tail_identity hn hp q]
  change (n:ℝ)*x^r*_≤C*((n:ℝ)*x^q)
  calc _≤((n:ℝ)*x^r)*(C*exp ((r-q)*u)):=by gcongr
       _=C*((n:ℝ)*(x^r*exp ((r-q)*u))):=by ring
       _=_:=by rw [cancel]
end SelfNormalized.Manuscript
