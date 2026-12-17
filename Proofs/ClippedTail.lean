import ScalarMills
open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked SelfNormalized.EndpointVariance

def windowConstant (B ρ:ℝ) :=
  let d:=(1-ρ^2)/8
  exp (1/2)*((sqrt (2*π))⁻¹*sqrt (π/(d/(3*B^2)))+3/d)
def tailConstant (B ρ:ℝ):=32*(1-exp (-1))⁻¹*windowConstant B ρ*sqrt (2*π)

set_option maxHeartbeats 800000 in
/-- Relative Gaussian upper bound for the actual truncated self-normalizer. Its
remaining premises beyond the row assumptions concern only scalar numerical scales. -/
theorem clipped_coordinate {q M A:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in atTop,∀ {p n k l:ℕ} (P:RowLaw p) (j:Fin p) (t:ℝ) (sym:Bool) {bC ρ₀ ρ:ℝ},
    0<n → 0<p → k+l≤n → 0<k+l → k+l≤3*k → k+l≤3*l → 1≤t → t≤(k+l:ℕ) →
    momentBound P q M → standardRows P → 0<bC → 0≤ρ₀ → 0≤ρ → ρ<1 → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure (Vec p)))=0) →
    tailScale n p q≤exp (1-D) → (sym=false → (wScale n p)^s≤exp (1-D)) →
    let τ:=(D*paperX n p)⁻¹
    let h:=(sqrt ((k:ℝ)+l))⁻¹
    let α:=h*t
    let β:= -(h^2)*t*t/2
    0<τ → |α|≤A*D^(3/2:ℝ)*paperX n p →
    (∀u∈({0,t^2,-t^2}:Set ℝ),|β+u*h^2|≤A*D^(5/2:ℝ)*(paperX n p)^2) →
    ρ₀+2*exp (2*exponentBound {j} τ (fun _=>α) (fun _=>β))*
      firstMomentBound {j} M (fun _=>α) (fun _=>β)+2*(M/τ^q)≤ρ →
    (array (P:Measure (Vec p)) (k+l)).real {y|t≤Deletion.root (fun i=>truncate τ (y i j))}≤
      tailConstant bC ρ*Deletion.gaussianTail t := by
  filter_upwards [one_half hq hm a1 s hs] with D main
  intro p n k l P j t sym bC ρ₀ ρ hn hp kn pos hk hl t1 tm mom std b0 hρ₀ hρ0 hρ gap zero tail cubic τ h α β tp na nb bud
  let m:ℝ:=k+l
  have mp:0<m := by dsimp [m];exact_mod_cast pos
  have hh:0<h := inv_pos.mpr (sqrt_pos.mpr mp)
  have t0:0<t := lt_of_lt_of_le (by norm_num) t1
  have tm':t≤m := by simpa [m] using tm
  let u:=fun x:Vec p=>truncate τ (x j)
  let f:=fun y=>h*u y-h^2*t/2*((u y)^2-1)
  let g:=fun y=>h^2*((u y)^2-1)
  have um:Measurable u := by unfold u truncate;exact (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply j).abs measurable_const) measurable_const
  have ff : cutPhase {j} τ (fun _=>h) (fun _=> -(h^2)*t/2)=f := by funext z;simp [cutPhase,f,u];ring
  have gg : cutPhase {j} τ (fun _=>0) (fun _=>h^2)=g := by funext z;simp [cutPhase,g,u]
  let C:=windowConstant bC ρ
  have wp:0≤C := by
    have rpos:0<1-ρ^2 := by nlinarith [mul_pos (sub_pos.mpr hρ) (show 0<1+ρ by linarith)]
    dsimp [C,windowConstant];positivity
  have cp1 : 0≤(1-exp (-1))⁻¹ := inv_nonneg.mpr (by linarith [exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)])
  have part (k' l':ℕ) (equal:k'+l'=k+l) (hbl:k+l≤3*l') :
      ((array (P:Measure (Vec p)) k').prod (array (P:Measure (Vec p)) l')).real (armed f g t)≤
        16*(1-exp (-1))⁻¹*C*sqrt (2*π)*Deletion.gaussianTail t := by
    have E:=main (k:=k') (l:=l') P j h t t t (t^2) 0 sym hn hp (by omega) (by omega) hh t0 (by nlinarith)
      mom std b0 hρ₀ hρ0 hρ gap zero tail cubic tp na nb bud
    dsimp only at E
    rw [ff,gg, mul_zero,neg_zero,exp_zero,mul_one,equal] at E
    have el : ((k+l:ℕ):ℝ)*(α^2/2)-t*t = -t^2/2 := by simpa only [Nat.cast_add,α,h,m] using exponent_eval (t:=t) mp
    change ((array (P:Measure (Vec p)) k').prod (array (P:Measure (Vec p)) l')).real (armed f g t) ≤
      8*((1-exp (-1))⁻¹*_)*exp (((k+l:ℕ):ℝ)*(α^2/2)-t*t) at E
    rw [el] at E
    have w:=window_eval (l:=(l':ℝ)) mp t0 tm' (by dsimp [m];exact_mod_cast hbl) b0 hρ0 hρ
    let U:=exp (1/2)*((sqrt (2*π))⁻¹*((1/t)*sqrt (π/(l'*((1-ρ^2)/8)/(bC^2/h^2))))+exp (-(l'*((1-ρ^2)/8)/(bC^2/h^2))*(bC^2/h^2)))
    change U≤C/t at w
    have us:=mul_le_mul_of_nonneg_left w cp1
    have cal:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left us (by norm_num : (0:ℝ)≤8)) (exp_pos (-t^2/2)).le
    apply E.trans (cal.trans _)
    have tails:=mul_le_mul_of_nonneg_left (mills_eval t1) (show 0≤8*(1-exp (-1))⁻¹*C by positivity)
    convert tails using 1 <;> ring
  have full:=two_halves (P:Measure (Vec p)) u um k l t0 pos
  have bs:= add_le_add (part k l rfl hl) (part l k (Nat.add_comm ..) hk)
  exact full.trans (bs.trans_eq (by unfold tailConstant C;ring))
end SelfNormalized.PhysicalTail
end
