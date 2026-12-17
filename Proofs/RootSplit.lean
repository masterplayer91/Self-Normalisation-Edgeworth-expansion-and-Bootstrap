import ScalarMarked
open MeasureTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open ScalarMarked
/-- Exact necessity for an upward excursion of a self-normalized root of two blocks.
Zero energy is handled by the convention of division in ℝ and a positive threshold. -/
theorem root_split {Ω:Type*} {k l:ℕ} (u:Ω→ℝ) (y:Fin k→Ω) (z:Fin l→Ω) {t:ℝ} (tp:0<t) (np:0<k+l) :
    let n:ℝ:=k+l
    let h:=(sqrt n)⁻¹
    let E:=rowsum (fun v=>(u v)^2) y+rowsum (fun v=>(u v)^2) z
    let S:=rowsum u y+rowsum u z
    let f:=fun v=>h*u v-h^2*t/2*((u v)^2-1)
    let g:=fun v=>h^2*((u v)^2-1)
    t≤S/sqrt E → (t-t*|rowsum g y|≤rowsum f y+rowsum f z) ∨
      (t-t*|rowsum g z|≤rowsum f y+rowsum f z) := by
  intro n h E S f g exc
  have n0 : 0<n := by dsimp [n];exact_mod_cast np
  have h0 : 0<h := inv_pos.mpr (sqrt_pos.mpr n0)
  have hn : h^2*n=1 := by dsimp only [h];rw [inv_pow,sq_sqrt n0.le,inv_mul_cancel₀ n0.ne']
  let V:=rowsum g y+rowsum g z
  let B:=rowsum f y+rowsum f z
  have giv (j:ℕ) (w:Fin j→Ω) : rowsum g w=h^2*(rowsum (fun v=>(u v)^2) w-j) := by
    simp only [rowsum,g,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have fv (j:ℕ) (w:Fin j→Ω): rowsum f w=h*rowsum u w-t/2*rowsum g w := by
    simp only [rowsum,f,g,Finset.sum_sub_distrib,←Finset.mul_sum];ring
  have vE : 1+V=h^2*E := by dsimp [V];rw [giv,giv];dsimp [E,n] at *;linarith only [hn,show h^2*(rowsum (fun v=>(u v)^2) y-↑k)+h^2*(rowsum (fun v=>(u v)^2) z-↑l) =
    h^2*(rowsum (fun v=>(u v)^2) y+rowsum (fun v=>(u v)^2) z)-h^2*(↑k+↑l) by ring]
  have vB : B=h*S-t*V/2 := by unfold B V S;rw [fv,fv];ring
  have e0 : 0≤E := add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have dr : 0<sqrt E := by
    by_contra! hn;have z: sqrt E=0 := le_antisymm hn (sqrt_nonneg _)
    rw [z,div_zero] at exc;linarith
  have xS := (le_div_iff₀ dr).mp exc
  have root : sqrt (1+V)=h*sqrt E := by rw [vE,sqrt_mul (sq_nonneg h),sqrt_sq h0.le]
  have one : 0≤1+V := vE ▸ mul_nonneg (sq_nonneg h) e0
  have low : 1+V/2-|V|/2≤sqrt (1+V) := by
    by_cases pos:0≤V
    · rw [abs_of_nonneg pos];linarith [Real.one_le_sqrt.mpr (show 1≤1+V by linarith)]
    · rw [abs_of_nonpos (le_of_not_ge pos),show 1+V/2- -V/2=1+V by ring];apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul_of_nonneg_left (show 1+V≤1 by linarith) one]
  have yb := mul_le_mul_of_nonneg_left low tp.le
  rw [root] at yb
  have Z := mul_le_mul_of_nonneg_left xS h0.le
  rw [show t*(h*sqrt E)=h*(t*sqrt E) by ring] at yb
  have yz:=yb.trans Z
  have rootLower : t-t*|V|/2≤B := by rw [vB];linarith only [show t*(1+V/2-|V|/2)=t+t*V/2-t*|V|/2 by ring,yz]
  have ab : |V|≤|rowsum g y|+|rowsum g z| := abs_add_le ..
  rcases le_total |rowsum g y| |rowsum g z| with i|i
  · right;have v : |V|≤2*|rowsum g z| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left v tp.le]
  · left;have v : |V|≤2*|rowsum g y| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left v tp.le]
end SelfNormalized.PhysicalTail
end
