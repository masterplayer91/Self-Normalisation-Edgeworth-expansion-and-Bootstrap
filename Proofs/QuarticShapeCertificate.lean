import PackedSubface
import NativeQuarticBlock
open Real Set Finset Filter Metric
open scoped BigOperators ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.CubeDensityChart
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]
def shiftedWidth {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:EV k×Θ→Fin p→ℝ)(v:EV k×Θ):EV k:=
  packedDisplacement F s (w ((2:ℝ) • v.1,v.2))
theorem shift_smooth {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:EV k×Θ→Fin p→ℝ){r:ℕ}
    (sm:ContDiff ℝ r w):ContDiff ℝ r (shiftedWidth F s w):=by
  let o:=fun v:EV k×Θ=>((2:ℝ) • v.1,v.2)
  have so:ContDiff ℝ r o:=(contDiff_fst.const_smul (2:ℝ)).prodMk contDiff_snd
  let un:=fun v:EV k×Θ=>fun j:Fin k=>∑i:Fin p,if packedLin F i=j then orientation (s i)*(w (o v) i-1) else 0
  have su:ContDiff ℝ r un:=by
    apply contDiff_pi.mpr;intro j
    apply ContDiff.sum;intro i _
    by_cases ij:packedLin F i=j
    · simp only [ij,if_true];exact contDiff_const.mul ((((contDiff_apply ℝ ℝ i).comp (sm.comp so))).sub contDiff_const)
    · simp only [ij,if_false];exact contDiff_const
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff).comp su

theorem shift_support {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:EV k×Θ→Fin p→ℝ){R:ℝ}
    (cut:∀v,R<‖v‖→∀j,w v j=1):∀v,R<‖v‖→shiftedWidth F s w v=0:=by
  intro v vr
  have a:‖v‖≤‖((2:ℝ) • v.1,v.2)‖:=by
    simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<2)]
    apply max_le_max_right;linarith only [norm_nonneg v.1]
  ext j;change (∑i:Fin p,if packedLin F i=j then orientation (s i)*(w ((2:ℝ) • v.1,v.2) i-1) else 0)=0
  simp [cut _ (vr.trans_le a)]

theorem global_compact_shape {k:ℕ}(r:ℕ)(g:EV k×Θ→EV k)(gd:ContDiff ℝ (r+1:ℕ) g)(R:ℝ)
    (cut:∀x,R<‖x‖→g x=0):∃(L:ℝ≥0)(M δ:ℝ),LipschitzWith L g ∧ 0≤M ∧ 0<δ ∧
      (∀x,‖g x‖≤M) ∧ δ*((L:ℝ)+M)≤1/2 ∧ OperatorCert g (r+1) δ:=by
  obtain ⟨M,mb⟩:=(isCompact_closedBall (0:EV k×Θ) R).exists_bound_of_continuousOn gd.continuous.continuousOn
  let lp:=max 0 M
  have mp:0≤lp:=le_max_left ..
  have bd(x):‖g x‖≤lp:=by
    by_cases h:‖x‖≤R
    · exact (mb x (by simpa [Metric.mem_closedBall,dist_eq_norm] using h)).trans (le_max_right ..)
    · rw [cut _ (lt_of_not_ge h),norm_zero];exact mp
  have cf:Continuous (fderiv ℝ g):=gd.continuous_fderiv (by exact_mod_cast Nat.le_add_left 1 r)
  obtain ⟨J,jb⟩:=(isCompact_closedBall (0:EV k×Θ) R).exists_bound_of_continuousOn cf.continuousOn
  let L:ℝ≥0:=⟨max 0 J,le_max_left ..⟩
  have lip:LipschitzWith L g:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (gd.differentiable (by exact_mod_cast Nat.le_add_left 1 r))
    intro x
    by_cases h:‖x‖≤R
    · exact (jb x (by simpa [Metric.mem_closedBall,dist_eq_norm] using h)).trans (le_max_right ..)
    · have es:g=ᶠ[𝓝 x](fun _=>0):=by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge h)] with y hy;exact cut y hy
      rw [es.fderiv_eq];simp [L]
  obtain ⟨δ,dp,K,sm,fix,rev,jet⟩:=operator_cert_from_fit (Nat.le_add_left 1 r) g gd lp R mp bd cut
  let den:ℝ:=2*((L:ℝ)+lp+1)
  have de:0<den:=by dsimp [den];positivity
  let d:=min δ den⁻¹
  refine ⟨L,lp,d,lip,mp,lt_min dp (inv_pos.mpr de),bd,?_,K,sm,?_,?_,jet⟩
  · apply (mul_le_mul_of_nonneg_right (min_le_right ..) (add_nonneg L.coe_nonneg mp)).trans
    change den⁻¹*(_+_)≤_;rw [inv_mul_eq_div,div_le_iff₀ de];dsimp [den];linarith
  · exact fun t B b h hb=>fix t B b h (hb.trans (min_le_left ..))
  · exact fun t B b h hb=>rev t B b h (hb.trans (min_le_left ..))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.global_compact_shape
