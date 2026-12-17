import SelfNormalized.Section816Bridge
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild Curvature TwoSided WildTangentStrip FineStrip RetainedSieve
open SelfNormalized.Specification (projectedGap rectangleMass)
open SelfNormalized.WildCube (Data relaxed)
set_option maxHeartbeats 2300000

theorem reflected_small {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s:ℝ},s≤3 → η≤gaussianMaxCDF A s →
    (sample P (k+l)).real {x|Hit (rows (negs p) x) (-s) 0} ≤ C*(1/(k+l:ℕ):ℝ):=by
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds ep)).exists
  let B:=3+|b|
  have Bn:0≤B:=by dsimp only [B];positivity
  obtain ⟨C,cp,scalar⟩:=low_face up r0 r1 Mn Bn
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  have gp:0<G:=exp_pos _
  have tp:0<normalTail 3:=by
    have cp:=normalTailConstant_pos
    exact (show 0<normalTailConstant*exp (-(3:ℝ)^2/2)/(1+3) by positivity).trans_le (normal_tail_lower (by norm_num))
  let P0:=G/normalTail 3
  have ppos:0<P0:=div_pos gp tp
  refine ⟨P0*C,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s su central
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have lb:b≤s:=by
    have one:=central.trans (WildWinnerShift.gaussian_max_marginal_tail A diag s).1
    have c:(gaussianReal 0 1).real (Iic b)<η:=by simpa only [cdf_eq_real] using hb
    exact le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
  have cap:|s|≤B:=by
    dsimp only [B];exact abs_le.mpr ⟨by linarith only [neg_abs_le b,lb],by linarith only [su,abs_nonneg b]⟩
  have size:(p:ℝ)≤P0:=by
    have den:=central_gaussian_tail_budget P A data fac Kp ep central
    have tail:normalTail 3≤normalTail s:=measureReal_mono (Ioi_subset_Ioi su)
    exact (le_div_iff₀ tp).mpr ((mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg p)).trans den)

  let z:=negs p
  let N:=k+l
  let E:=fun j:Fin p=>{x:Rows N p|Face x j (-s) 0}
  have each(j):(sample (law z P) N).real (E j)≤C*(1/N):=by
    have negcap:|-s|≤B:=by rwa [abs_neg]
    have m:=scalar bal₁ bal₂ (law z P) (rotated _ P data) (rotate_gap z gap) j negcap
      (fun _=>0) (fun _=>0) measurable_const measurable_const (fun _=>le_rfl) (fun _=>le_rfl)
      (integrable_zero ..) (integrable_zero ..)
    simpa [E,N] using m
  have priced:=(measureReal_iUnion_fintype_le (μ:=sample (law z P) N) E).trans
    (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at priced
  have pull:(sample P N).real (rows z ⁻¹' ⋃j,E j)≤(sample (law z P) N).real (⋃j,E j):=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law z P N).measure_preimage_le _)
  apply (measureReal_mono ?_).trans (pull.trans (priced.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size cp.le) (by positivity))))
  intro x hx
  obtain ⟨j,hj⟩:=hx
  exact mem_iUnion.mpr ⟨j,hj⟩

theorem hit_zero {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C:ℝ,0<C ∧ ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s:ℝ},η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η →
    (sample P (k+l)).real {x|Hit x s 0} ≤ C*(rate (k+l) p)^2 := by
  obtain ⟨C,cp,all⟩:=central_faces up r0 r1 Mn Kp ep eu zero_lt_one
  refine ⟨C,cp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s lo hi
  have h:=all bal₁ bal₂ P A data gap fac lo hi (le_refl (0:ℝ))
    (fun _=>0) (fun _=>0) measurable_const measurable_const (fun _=>le_rfl) (fun _=>le_rfl)
    (integrable_zero ..) (integrable_zero ..) (by simp) (fun _ _=>⟨integrable_zero ..,integrable_zero ..,by simp⟩)
  simpa using h

theorem outer_identity {n p:ℕ} [NeZero n] (x:Rows n p) (s:ℝ) (j:Fin p) :
    outerStat s (fun _=>0) x j = tangentColumn s j x := by
  unfold outerStat
  rw [add_zero,←origLift_eq x j s (NeZero.pos n)]
  unfold tangentColumn coordinateEmpiricalSquare origδ origL
  ring

theorem reflected_hit {n p:ℕ} (x:Rows n p) (s:ℝ) (j:Fin p)
    (obs:column x j ≤ s) (hi:s<tangentColumn s j x) :
    Hit (rows (negs p) x) (-s) 0 := by
  have c:column (rows (negs p) x) j = -column x j := by
    simp [column,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
  have t:tangentColumn (-s) j (rows (negs p) x) = -tangentColumn s j x := by
    simp [tangentColumn,coordinateEmpiricalSquare,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
    <;>ring
  exact ⟨j,by linarith only [obs,c], by rw [add_zero,t];linarith only [hi]⟩
end OrdinaryWildThreeHalves.Section811.Bridge
