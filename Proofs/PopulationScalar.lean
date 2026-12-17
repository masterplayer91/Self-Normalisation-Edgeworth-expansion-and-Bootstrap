import TailGeometry
open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked SelfNormalized.EndpointVariance

theorem root_bound {m:ℕ} (u:Fin m→ℝ) : Deletion.root u≤m := by
  let E:=∑ i,u i^2
  have en:0≤E:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have ep : 0≤sqrt E:=sqrt_nonneg _
  change (∑ i,u i)/sqrt E≤m
  rcases eq_or_lt_of_le ep with ez|ez
  · rw [←ez,div_zero];positivity
  · apply (div_le_iff₀ ez).mpr
    calc _ ≤ ∑ _ : Fin m,sqrt E := Finset.sum_le_sum fun i _=>
                    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun i=>u i^2)
                        (fun i _=>sq_nonneg (u i)) (Finset.mem_univ i))
         _ = _ := by simp

/-- The scalar localization tail from the population model assumptions. The original
cutoff n,p is retained for every sample size m between n/2 and n. No exponential
moments, intermediate projected estimates, transform assumptions or numeric source
bounds appear. At zero joint skewness no separate restriction on wScale is used. -/
theorem clipped_band {q M H bC ρ₀ ρ:ℝ} (hq:3≤q) (hm:0≤M) (H0:0≤H) (b0:0<bC)
    (r0:0≤ρ₀) (rsep:ρ₀<ρ) (r1:ρ<1) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in atTop,∀ {p n m:ℕ} (P:RowLaw p) (j:Fin p) (t:ℝ) (sym:Bool),
    0<n → 0<p → n≤2*m → m≤n → 2≤t → t≤H*sqrt (ell p+D) →
    momentBound P q M → standardRows P → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-D) → (sym=false → (wScale n p)^s≤exp (1-D)) →
    let τ:=(D*paperX n p)⁻¹
    (array (P:Measure (Vec p)) m).real {y|t≤Deletion.root (fun i=>truncate τ (y i j))}≤
      tailConstant bC ρ*Deletion.gaussianTail t := by
  have Q:0<q:=by linarith
  have rr:0≤ρ:=r0.trans rsep.le
  filter_upwards [clipped_coordinate (A:=2) hq hm (by norm_num) s hs,
    manuscript_cutoff_growth Q, TiltedHalf.face_budget (q:=q) (M:=M) (γ:=1/(2*q)) (by linarith) hm (by positivity) rsep,
    eventually_ge_atTop (4*H^2),eventually_ge_atTop (1:ℝ)] with D clip cut face dom d1
  intro p n m P j t sym hn hp half mn t2 tH mom std gap zero tail cubic τ
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have L1 : 1≤ell p:=by unfold ell;linarith [Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have xp : 0<paperX n p := by unfold paperX;exact div_pos (sqrt_pos.mpr (by linarith)) (sqrt_pos.mpr np)
  have τp:0<τ := by dsimp [τ];positivity
  by_cases tm:t≤m
  · have m2 : 2≤m:=by exact_mod_cast (show (2:ℝ)≤m by linarith)
    obtain ⟨k,l,eqs,hk,hl⟩ : ∃k l:ℕ,m=k+l ∧ k+l≤3*k ∧ k+l≤3*l :=
      ⟨m/2,m-m/2,by omega,by omega,by omega⟩
    subst m
    have eqm : 0<(k:ℝ)+l := by exact_mod_cast (show 0<k+l by omega)
    have mf:(n:ℝ)≤2*((k:ℝ)+l) := by exact_mod_cast half
    have geom:=scalar_geometry np eqm mf L1 d1 H0 dom (by linarith : 0≤t) tH
    have hh:0<(sqrt ((k:ℝ)+l))⁻¹:=by positivity
    have fact: exp (1/(2*q)*D)≤τ := by
      rw [show 1/(2*q)*D=D/(2*q) by ring];apply cut n (paperX n p) (by exact_mod_cast hn) xp
      rw [population_tail_identity hn hp];exact tail
    have bud:=face j fact hh geom.1 geom.1
    exact clip P j t sym hn hp mn (by omega) hk hl (by linarith) tm mom std b0 r0 rr r1 gap zero tail cubic τp geom.2.1 geom.2.2 bud
  · have empty:{y:Fin m→Vec p|t≤Deletion.root (fun i=>truncate τ (y i j))}=∅ := by
      ext y;constructor;intro hy;exact False.elim (tm ((show t≤Deletion.root (fun i=>truncate τ (y i j)) from hy).trans (root_bound _)));intro hy;exact False.elim hy
    rw [empty,measureReal_empty]
    have pos:0<1-ρ^2:=by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
    have pos2:0<1-exp (-1):=by linarith [exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)]
    exact mul_nonneg (by unfold tailConstant windowConstant;positivity) ENNReal.toReal_nonneg
end SelfNormalized.PhysicalTail
end
