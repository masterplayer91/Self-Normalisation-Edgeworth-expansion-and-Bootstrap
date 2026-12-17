import CubeGaussianRank
open MeasureTheory ProbabilityTheory Real Set Finset Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments PositiveScalar ShiftedInversion

theorem factor_marginal_preserving {p} (A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(A*A.transpose) j j=1) (j:Fin p):
    MeasurePreserving (fun z=> (A*ᵥz) j) (freq p) normalRef:=by
  have mA:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have m:=ProjectedSandwich.factorLaw_marginal A diag j
  unfold ProjectedSandwich.factorLaw at m
  exact ⟨(measurable_pi_apply j).comp mA,by simpa [Measure.map_map (measurable_pi_apply j) mA] using m⟩

def radiusCDF {p} (A:Matrix (Fin p) (Fin p) ℝ) (t:ℝ):ℝ:=(freq p).real {z|‖A*ᵥz‖≤t}

theorem radiusCDF_lip {p} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀j,(A*A.transpose) j j=1)
    (s t:ℝ): |radiusCDF A t - radiusCDF A s| ≤ 4*p*|t-s|:=by
  have oneSide (v w:ℝ): radiusCDF A w ≤ radiusCDF A v + 4*p*|w-v|:=by
    let e:=|w-v|
    let N (j:Fin p):={z:Vec p|(A*ᵥz) j∈Icc (v-e) (v+e)∪Icc (-v-e) (-v+e)}
    have e0:0≤e:=abs_nonneg _
    have hsub: {z:Vec p| ‖A*ᵥz‖≤w}⊆{z:Vec p|‖A*ᵥz‖≤v} ∪ ⋃j,N j:=by
      intro z hz
      by_cases h:‖A*ᵥz‖≤v
      · exact Or.inl h
      · apply Or.inr
        have bad:¬∀j,‖(A*ᵥz) j‖≤v:=fun hf=>h ((pi_norm_le_iff_of_nonempty (A*ᵥz)).mpr hf)
        push_neg at bad
        obtain ⟨j,jb⟩:=bad
        have upper:‖(A*ᵥz) j‖≤w:= (norm_le_pi_norm _ j).trans hz
        have we:w≤v+e:=by dsimp [e];linarith [le_abs_self (w-v)]
        rw [Real.norm_eq_abs] at jb upper
        apply mem_iUnion.mpr;refine ⟨j,?_⟩
        rcases le_total 0 ((A*ᵥz) j) with pos|neg
        · rw [abs_of_nonneg pos] at jb upper;exact Or.inl ⟨by linarith,by linarith⟩
        · rw [abs_of_nonpos neg] at jb upper;exact Or.inr ⟨by linarith,by linarith⟩
    have cb (j): (freq p).real (N j)≤4*e:=by
      let H:=Icc (v-e) (v+e) ∪ Icc (-v-e) (-v+e)
      have me:MeasurableSet H:=measurableSet_Icc.union measurableSet_Icc
      have pf:=factor_marginal_preserving A diag j
      have b:= (measureReal_union_le (μ:=normalRef) (Icc (v-e) (v+e)) (Icc (-v-e) (-v+e))).trans
        (add_le_add (gaussian_interval v e e0) (gaussian_interval (-v) e e0))
      exact (congrArg ENNReal.toReal (pf.measure_preimage me.nullMeasurableSet)).trans_le (b.trans_eq (by ring))
    have allb:= (measureReal_iUnion_fintype_le (μ:=freq p) N).trans ((Finset.sum_le_sum (s:=univ) fun j _=>cb j).trans_eq (by simp;ring : (∑_i:Fin p,4*e)=4*p*|w-v|))
    apply (measureReal_mono (μ:=freq p) hsub).trans
    exact (measureReal_union_le ..).trans (add_le_add_left allb _)
  have h:=oneSide s t
  have g:=oneSide t s
  rw [abs_sub_comm s t] at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gaussian_cube_level {p} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀j,(A*A.transpose) j j=1)
    {η a:ℝ}(ep:0<η)(ap:0<a)(hi:a≤1-η):
    let R:=sqrt ((p:ℝ)/η)
    a≤radiusCDF A R ∧ 0≤factorRadius A a ∧ factorRadius A a ≤R ∧ radiusCDF A (factorRadius A a)=a:=by
  intro R
  have pp:0<(p:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have R0:0<R:=by dsimp [R];positivity
  have R2:R^2=(p:ℝ)/η:=sq_sqrt (by positivity)
  have mA:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  let E:={z:Vec p|‖A*ᵥz‖≤R}
  have he:MeasurableSet E:=measurableSet_le mA.norm measurable_const
  have bnds (j:Fin p): (freq p).real {z|R^2≤((A*ᵥz) j)^2}≤1/R^2:=by
    have pf:=factor_marginal_preserving A diag j
    have me:MeasurableSet {u:ℝ|R^2≤u^2}:=measurableSet_le measurable_const (by fun_prop)
    have bd:=normal_square_bad 1 (R^2) (sq_pos_of_pos R0)
    simp only [one_pow,one_mul] at bd
    exact (congrArg ENNReal.toReal (pf.measure_preimage me.nullMeasurableSet)).trans_le bd
  have sub:Eᶜ⊆⋃j:Fin p,{z|R^2≤((A*ᵥz) j)^2}:=by
    intro z hz
    have bad:¬∀j,‖(A*ᵥz) j‖≤R:=fun e=>hz ((pi_norm_le_iff_of_nonempty (A*ᵥz)).mpr e)
    push_neg at bad;obtain ⟨j,hi⟩:=bad
    have e:=pow_le_pow_left₀ R0.le hi.le 2
    apply mem_iUnion.mpr;refine ⟨j,?_⟩;simpa [Real.norm_eq_abs] using e
  have be: (freq p).real Eᶜ≤η:=by
    apply (measureReal_mono sub).trans
    apply (measureReal_iUnion_fintype_le ..).trans
    apply (sum_le_sum (s:=univ) fun j _=>bnds j).trans_eq
    simp;rw [R2];field_simp
  rw [measureReal_compl he,measureReal_univ_eq_one] at be
  have top:a≤radiusCDF A R:=by change a≤(freq p).real E;linarith
  have c:Continuous (radiusCDF A):=by
    apply LipschitzWith.continuous (K:=⟨4*p,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul;intro x y;simpa only [Real.dist_eq,NNReal.coe_mk] using radiusCDF_lip A diag y x
  have m:Monotone (radiusCDF A):=fun _ _ h=>measureReal_mono (μ:=freq p) (fun _ hh=>le_trans hh h)
  have bot (t:ℝ)(hn:t<0):radiusCDF A t=0:=by
    have E':{z:Vec p|‖A*ᵥz‖≤t}=∅:=by ext z; simp [not_le_of_gt (hn.trans_le (norm_nonneg _))]
    simp [radiusCDF,E']
  let E' : Set ℝ:={t|a≤radiusCDF A t}
  have nn (t:ℝ) (ht:t∈E'):0≤t:=by
    by_contra bad
    have ng:t<0:=lt_of_not_ge bad
    change a≤radiusCDF A t at ht
    rw [bot _ ng] at ht
    exact (not_le_of_gt ap) ht
  have lb:BddBelow E':=⟨0,nn⟩
  refine ⟨top,le_csInf (show E'.Nonempty from ⟨R,top⟩) nn,csInf_le lb (show R∈E' from top),?_⟩
  change radiusCDF A (TwoRun.lowerQuantile (radiusCDF A) a) = a
  exact TwoRun.value_at_lowerQuantile c m ⟨-1,by rw [bot _ (by norm_num)];exact ap⟩ ⟨R,top⟩
end SelfNormalized.EmpiricalCube
