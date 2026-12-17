import Wild45.Affine
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

def represent (t : ℝ) := localQ (fun u z => base .absolute z-targetRank t u) 0
theorem represent_near (tp : 0 < t) :
    Tendsto (represent t) (𝓝 0) (𝓝 t) ∧
    ∀ᶠ u in 𝓝 0, 0 < represent t u ∧ base .absolute (represent t u) = targetRank t u := by
  have e := local_root (t:=t) (a:=0) (fun u z => base .absolute z-targetRank t u)
    (((base_cont .absolute).comp continuous_snd).sub ((target_cont t).comp continuous_fst))
    (fun u y z h => sub_lt_sub_right (base_mono .absolute h) _) (by simp [target_zero])
  refine ⟨e.1,?_⟩
  filter_upwards [e.1.eventually (lt_mem_nhds tp),e.2] with x h k
  exact ⟨h,sub_eq_zero.mp k⟩

def finalSix (t u : ℝ) :=
  sixth .absolute u (represent t u) - blend t u -
  2*rA (represent t u) t * (2*A4 t + blend t u*u^2)*u^2

theorem limit_finalSix (tp : 0 < t) :
    Tendsto (finalSix t) (𝓝 0) (𝓝 ((296/21)*L6 t)) := by
  have p := (represent_near tp).1
  have id0 : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
  have q := ((sixth_cont .absolute).tendsto (0,t)).comp (id0.prodMk_nhds p)
  have r := (ra_cont.tendsto (t,t)).comp (p.prodMk_nhds tendsto_const_nhds)
  have b := (blend_cont t).tendsto 0
  have v := (q.sub b).sub (((tendsto_const_nhds (x:=(2:ℝ)) |>.mul r).mul
    ((tendsto_const_nhds (x:=2*A4 t)).add (b.mul (id0.pow 2)))).mul (id0.pow 2))
  rw [s0,blend_zero] at v
  convert v using 2
  ring

theorem two_action (tp : 0 < t) (η : ℝ) :
    ∀ᶠ u in 𝓝 0, action twoRun η u (base .absolute t) =
      base .absolute t + finalSix t u*u^6 := by
  filter_upwards [(represent_near tp).2] with u hu
  have k : A4 (represent t u) - A4 t =
      rA (represent t u) t * (base .absolute (represent t u) - base .absolute t) :=
    ratio_eq .absolute _ _ _ _
  rw [hu.2,targetRank] at k
  rw [twoRun,action,target_eq u tp,←hu.2,score_base u hu.1,F6,hu.2,targetRank]
  unfold finalSix
  linear_combination 2*u^4*k

theorem two_expansion (η : ℝ) : LocalExpansion twoRun η := by
  intro t tp _
  have e := even_action (R:=twoRun) rfl η (base .absolute t)
  change Tendsto (fun x : ℝ => (averaged twoRun η (level .absolute t) x -
    level .absolute t)/x^6) _ (𝓝 (leading twoRun t))
  have c : leading twoRun t = (296/21)*L6 t := by
    obtain ⟨_,_,u,v⟩ := actual_moments
    rw [twoRun,leading,u,v,two_run_moments.2.2]
  rw [c,←base_level .absolute tp]
  refine ((limit_finalSix tp).mono_left nhdsWithin_le_nhds).congr' ?_
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [pos,(two_action tp η).filter_mono nhdsWithin_le_nhds] with x xp h
  rw [e,h,add_sub_cancel_left,mul_div_cancel_right₀ _ (by positivity)]

end Wild45
