import AdaptiveTangent
import AdaptiveRelativeGauge
open MeasureTheory Real Filter
open scoped ENNReal BigOperators symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open CutProjection ScalarMarked Specification Experiments EndpointVariance PhysicalTail
/-- The sharp adaptive relative-order nonlinear correction under the row's polynomial
moments and singleton Cramér condition. Both sides of the comparison are evaluated on
one iid array. The skew correction vanishes under marginal zero skew. -/
theorem relative_tangent {q M b ρ₀ ρ:ℝ} (hq:3≤q) (q4:q≤4) (M0:0≤M) (bp:0<b)
    (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    ∃ K B:ℝ,0<K ∧ 0<B ∧ ∀ᶠ τ:ℝ in atTop,∀ {p n:ℕ} (P:RowLaw p) (j:Fin p) (r x h:ℝ)
    (weak:Bool),2≤n → (n:ℝ)*r^2=1 → 0<r → 0≤x → max 1 x≤h → r*h*τ=1 →
    momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let u:=fun y:Vec p=>truncate τ (y j)
    let f:=fun y=>r*u y-r^2*x/2*(u y^2-1)
    (n:ℝ)*(K*τ^(-q))≤1 → (n:ℝ)*(4*|γ|/τ^3)≤1 →
    (array (P:Measure (Vec p)) n).real
      ({z|exceed weak x (Deletion.root (fun i=>u (z i)))} ∆ {z|exceed weak x (rowsum f z)}) ≤
     B*Deletion.gaussianTail x*((n:ℝ)*τ^(-q)+((n:ℝ)*γ/τ^3)^2):=by
  obtain ⟨K,C,Kp,Cp,main⟩:=adaptive_tangent hq q4 M0 bp rn rg r1
  let g:=(1-ρ^2)/8
  have gp:0<g:=by dsimp [g];nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  obtain ⟨B,Bp,H⟩:=relative_gauge Kp Cp (show 0<g/3 by positivity)
  refine ⟨K,B,Kp,Bp,?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ)] with τ hm t1
  intro p n P j r x h weak n2 norm rp xn hbig size mom std gap γ u f es ws
  obtain ⟨k,l,nEq,kp,lp,bk,bl⟩:∃k l:ℕ,n=k+l ∧ 0<k ∧ 0<l ∧ k+l≤3*k ∧ k+l≤3*l:=
    ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩
  subst n
  let a:=max 1 x
  have a1:1≤a:=le_max_left ..;have xa:x≤a:=le_max_right ..
  have an:0≤a:=by linarith
  have hp:0<h:=by linarith
  have main:=hm P j k l r a x h weak kp lp bk bl norm rp xn an hbig (xa.trans hbig) hp size mom std gap
  dsimp only at main
  simp only [Nat.cast_add] at norm es ws ⊢
  have H':=H (γ:=γ) q4 (by exact_mod_cast (show 1≤k+l by omega) : (1:ℝ)≤(k:ℝ)+l)
    t1 xn hbig rp size norm
  dsimp only at H'
  have eq: ((k:ℝ)+l)*(g/3)=(((k:ℝ)+l)*((1-ρ^2)/8)/3):=by dsimp only [g];ring
  rw [eq] at H'
  exact (main es ws).trans H'
end SelfNormalized.AdaptiveMarks
end
