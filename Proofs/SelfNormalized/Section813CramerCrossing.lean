/-
  §8.13.1 crossing at rate D²/n: the same-data crossing under a tilt `θ·v` of the rows, with the
  scalar floor `ρ'^{N/3}` from the data Cramér condition (C) instead of Debraj's `1/√N`.
  * `tangent_conc_rowTilt`: tangent half-sum concentration `K h + (96/43)ρ'^i`, all `h ≥ 0`.
  * `same_data_cramer`: the joined crossing on the full tilted sample, with half widths.
-/
import SelfNormalized.Section813JoinedCrossing

noncomputable section

open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

/-- Tangent half-sum concentration under a row tilt, at every width `h ≥ 0`. -/
theorem tangent_conc_rowTilt {p:ℕ} (P:ProbabilityMeasure (Vec p)) {g:Vec p→ℝ}
    (gm:Measurable g) {L:ℝ} (cap:∀x,|g x|≤L) (j:Fin p) (bt:ℝ) {b ρ:ℝ} (hb:0<b)
    (hcr:∀s,b≤|s|→‖∫y,Complex.exp (↑(s*WildTangentStrip.tangentValue bt (y j))*Complex.I)
        ∂(P:Measure (Vec p))‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ + 2 * exp (2 * L) * (∫ x, |g x| ∂(P : Measure (Vec p))) < 1)
    {i n:ℕ} [NeZero n] (hi : 0 < i) (card : n ≤ 3 * i) (z h:ℝ) (hh:0≤h) :
    (sample (rowTilt P g gm cap) i).real {x| |WildTangentStrip.tangentHalf n bt j x-z|≤h}≤
      (48/43*(√3*√(π/((1-(ρ+2*exp (2*L)*∫x,|g x| ∂(P:Measure (Vec p)))^2)/(8*b^2)))))*h+
        96/43*(ρ+2*exp (2*L)*∫x,|g x| ∂(P:Measure (Vec p)))^i:=by
  set ρ':=ρ+2*exp (2*L)*∫x,|g x| ∂(P:Measure (Vec p))
  set c:=√(π/((1-ρ'^2)/(8*b^2)))
  have pos:∀δ:ℝ,0<δ→(sample (rowTilt P g gm cap) i).real
      {x| |WildTangentStrip.tangentHalf n bt j x-z|≤δ}≤48/43*(√3*δ*c+2*ρ'^i):=by
    intro δ hδ
    exact generic_tangent_cramer (P:Measure (Vec p)) (measurable_pi_apply j) bt gm cap hb hcr hρ0 hρ'
      (Nat.pos_of_ne_zero (by omega)) card z hδ
  rcases eq_or_lt_of_le hh with h0|hp
  · subst h0
    apply le_of_forall_pos_le_add
    intro ε hε
    have cn:0≤c:=Real.sqrt_nonneg _
    set δ:=ε/(48/43*√3*c+1)
    have hδ:0<δ:=div_pos hε (by positivity)
    have sub:{x:Rows i p| |WildTangentStrip.tangentHalf n bt j x-z|≤0}⊆
        {x| |WildTangentStrip.tangentHalf n bt j x-z|≤δ}:=fun x hx=>le_trans hx hδ.le
    refine (measureReal_mono sub (measure_ne_top _ _)).trans ((pos δ hδ).trans ?_)
    have e1:48/43*√3*c*δ≤ε:=by
      have q:(48/43*√3*c)*δ≤(48/43*√3*c+1)*δ:=by nlinarith
      have r:(48/43*√3*c+1)*δ=ε:=by simp only [δ]; field_simp; ring
      linarith
    nlinarith
  · exact (pos h hp).trans_eq (by ring)

/-- **Same-data crossing at an exponentially small floor.** Under the row tilt `θ·v`, the
self-normalized column strip with half-measurable widths costs
`Kc(3(E w₁ + E w₂) + 4(|s|+d)S) + (192/43)(ρ'^k + ρ'^m)`. -/
theorem same_data_cramer {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n]
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K θ L V:ℝ} (data:dataClass P M κ K)
    (v:Vec p→ℝ) (vm:Measurable v)
    (v2:Integrable (fun y=>v y^2) (P:Measure (Vec p))) (vV:(∫y,v y^2 ∂(P:Measure (Vec p)))≤V)
    (cap:∀y,|θ*v y|≤L) (j:Fin p) {s d b ρ:ℝ} (dn:0≤d) (hb:0<b)
    (hcr:∀t,b≤|t|→‖∫y,Complex.exp (↑(t*WildTangentStrip.tangentValue (s/(2*sqrt n)) (y j))*Complex.I)
        ∂(P:Measure (Vec p))‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ + 2 * exp (2 * L) * (∫ x, |θ * v x| ∂(P : Measure (Vec p))) < 1)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x) :
    let Q:=rowTilt P (fun y=>θ*v y) (measurable_const.mul vm) cap
    let ρ':=ρ+2*exp (2*L)*∫x,|θ*v x| ∂(P:Measure (Vec p))
    let Kc:=48/43*(√3*√(π/((1-ρ'^2)/(8*b^2))))
    let S:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|θ| *((M+1+V)/2))^2
    let W:=fun x:Rows (k+m) p=>w₁ (WildTangentStrip.halves k m x).1+w₂ (WildTangentStrip.halves k m x).2
    Integrable w₁ (sample Q k) → Integrable w₂ (sample Q m) →
    (sample Q (k+m)).real {x| |column x j-s|≤W x ∧ W x≤d}≤
      Kc*(3*((∫x,w₁ x ∂sample Q k)+(∫y,w₂ y ∂sample Q m))+4*(|s|+d)*S)+
        2*(96/43*(ρ'^k+ρ'^m)):=by
  intro Q ρ' Kc S W wi₁ wi₂
  have hρn:0≤ρ':=by
    have:0≤∫x,|θ*v x| ∂(P:Measure (Vec p)):=integral_nonneg fun _=>abs_nonneg _
    positivity
  have Kn:0≤Kc:=by positivity
  have en:0≤96/43*(ρ'^k+ρ'^m):=by positivity
  have conc {i:ℕ} (hi : 0 < i) (card : n ≤ 3 * i) (ei:ρ'^i≤ρ'^k+ρ'^m) (z h:ℝ) (hh:0≤h):
      (sample Q i).real {x| |WildTangentStrip.tangentHalf n (s/(2*sqrt n)) j x-z|≤h}≤
        Kc*h+96/43*(ρ'^k+ρ'^m):=by
    have t:=tangent_conc_rowTilt P (measurable_const.mul vm) cap j (s/(2*sqrt n)) hb hcr hρ0 hρ' hi card z h hh
    exact t.trans (add_le_add_left (mul_le_mul_of_nonneg_left ei (by norm_num)) _)
  have c₁:=conc (i:=k) (Nat.pos_of_ne_zero (NeZero.ne k)) bal₁ (le_add_of_nonneg_right (by positivity))
  have c₂:=conc (i:=m) (Nat.pos_of_ne_zero (NeZero.ne m)) bal₂ (le_add_of_nonneg_left (by positivity))
  have sq₁:=half_scatter_general (m:=k) (n:=n) P data v vm v2 vV cap j (by omega) bal₁
  have sq₂:=half_scatter_general (m:=m) (n:=n) P data v vm v2 vV cap j (by omega) bal₂
  have J:=joined_crossing_general sizes Q j dn Kn en c₁ c₂ sq₁ sq₂ w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
  let E:Set (Rows k p×Rows m p):={z| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}
  have app:Measurable (fun z:Rows k p×Rows m p=>Fin.append z.1 z.2):=by
    apply measurable_pi_lambda;intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_apply j).comp (measurable_fst (β:=Rows m p))
    · simpa only [Fin.append_right] using (measurable_pi_apply j).comp (measurable_snd (α:=Rows k p))
  have ve:=((wm₁.comp measurable_fst).add (wm₂.comp measurable_snd))
  have cm:Measurable (fun x:Rows (k+m) p=>column x j):=by unfold column;fun_prop
  have em:MeasurableSet E:=(measurableSet_le ((cm.comp app).sub_const s).abs ve).inter (measurableSet_le ve measurable_const)
  have eq:{x:Rows (k+m) p | |column x j-s|≤W x ∧ W x≤d}=(WildTangentStrip.halves k m) ⁻¹' E:=by
    ext x;change _↔ |column (Fin.append (WildTangentStrip.halves k m x).1 (WildTangentStrip.halves k m x).2) j-s|≤_ ∧ _
    rw [WildTangentStrip.recover_halves];rfl
  have cut:=WildTangentStrip.iid_halves_preserving Q k m
  rw [eq,cut.measureReal_preimage em.nullMeasurableSet]
  exact J.trans (le_of_eq (by ring))

end Section813
end OrdinaryWildThreeHalves
