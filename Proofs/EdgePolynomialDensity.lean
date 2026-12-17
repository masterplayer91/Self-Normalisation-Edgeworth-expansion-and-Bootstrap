import SpatialDegree
import PopulationGaussian
section
open MeasureTheory Real Set Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.OperatorCylinder SelfNormalized.GrowingGaussian
open SelfNormalized.Experiments SelfNormalized.MomentJets SelfNormalized.ProjectedSandwich

/-- Finite ordered derivatives of the actual Gaussian density are a
source-dependent polynomial of weighted degree times the same density. -/
theorem kernel_word_degree {p} (R H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:R*H=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) (w:List (Slot p)) :
    ∃f:Params p→Vec p→ℝ,SpatialPoly (weight w) f ∧
      ∀v∈box p,∀y,evalWord (fun z=>densityKernel H z y) w v=f v y*densityKernel H v y := by
  induction w with
  | nil=>exact ⟨fun _ _=>1,.coeff _ contDiffOn_const,by simp [evalWord]⟩
  | cons j w ih=>
    obtain ⟨f,pf,C⟩:=ih
    obtain ⟨df,pdf,der⟩:=pf.source_derivative j
    obtain ⟨s,ps,ds⟩:=density_generators R H sym inv j
    let G:=fun (v:Params p) y=>df v y+f v y*s v y
    have bound:SpatialPoly (weight (j::w)) G:=by
      change SpatialPoly (degree j+weight w) _
      have a:=pdf.mono (Nat.le_add_left (weight w) (degree j))
      have b:=pf.mul ps
      rw [Nat.add_comm] at b
      exact a.add b
    refine ⟨G,bound,?_⟩
    intro v hv y
    have cr:=slot_germ isOpen_ball (F:=evalWord (fun z=>densityKernel H z y) w)
      (G:=fun z=>f z y*densityKernel H z y) (fun _ h=>C _ h y) j hv
    have sd:=along_d isOpen_ball (smooth_density_kernel H hl lo y) j hv
    have ee:partialSlot j (fun z=>densityKernel H z y) v=s v y*densityKernel H v y:=ds v hv y
    rw [ee] at sd
    have prod:=(der v hv y).mul sd
    change partialSlot j _ v=_
    rw [cr]
    simp only [partialSlot,update_move,prod.deriv,show move v j 0=v by simp [move],G]
    ring

private theorem kernel_nonnegative {p} (H:Matrix (Fin p) (Fin p) ℝ) (y:Vec p) :
    0≤densityKernel H 0 y :=by
  unfold densityKernel shape
  exact div_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _=>sqrt_nonneg _)) (exp_pos _).le)
    (integral_nonneg fun _=>(exp_pos _).le)

private theorem kernel_meas {p} (H:Matrix (Fin p) (Fin p) ℝ):
    Measurable (densityKernel H 0) :=by unfold densityKernel affineIn shape GaussianOrthant.bil;fun_prop

theorem factor_eq_kernel {p} (A H:Matrix (Fin p) (Fin p) ℝ) (inv:H*(A*A.transpose)=1)
    {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) :
    factorLaw A=volume.withDensity (fun y=>ENNReal.ofReal (densityKernel H 0 y)) :=by
  have z: (0:Params p)∈box p:=mem_ball_self (by norm_num)
  have int:Integrable (densityKernel H 0):=(boundary_word_integral A H inv hl lo [] z MeasurableSet.univ).1
  ext B hb
  rw [MeasureTheory.withDensity_apply _ hb,←ofReal_integral_eq_lintegral_ofReal int.restrict (ae_of_all _ (kernel_nonnegative H))]
  rw [←gaussian_boundary_density A H inv B hb 0 (by simp),←factorLaw_boundary A B hb,
    ofReal_measureReal]

theorem polynomial_word_measure {p} (A H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) (w:List (Slot p)) :
    ∃P:RealSourcePoly p,P.totalDegree≤weight w ∧
      Integrable (fun y=>MvPolynomial.eval y P) (factorLaw A) ∧
      ∀B: Set (Vec p),MeasurableSet B→evalWord (gaussianBoundary A B) w 0=∫y in B,MvPolynomial.eval y P ∂factorLaw A :=by
  obtain ⟨f,pf,ef⟩:=kernel_word_degree _ H sym (Matrix.mul_eq_one_comm.mp inv) hl lo w
  obtain ⟨P,deg,pe⟩:=pf.at_parameter 0
  have z:(0:Params p)∈box p:=mem_ball_self (by norm_num)
  have pr(y:Vec p): evalWord (fun v=>densityKernel H v y) w 0=densityKernel H 0 y*MvPolynomial.eval y P:=by
    rw [ef _ z,pe];ring
  have m:Measurable (fun y=>ENNReal.ofReal (densityKernel H 0 y)):=(kernel_meas H).ennreal_ofReal
  have hpos (y:Vec p) :=ENNReal.toReal_ofReal (kernel_nonnegative H y)
  have inte: Integrable (fun y=>densityKernel H 0 y*MvPolynomial.eval y P) :=by
    simpa only [pr] using (boundary_word_integral A H inv hl lo w z MeasurableSet.univ).1
  refine ⟨P,deg,?_,?_⟩
  · rw [factor_eq_kernel A H inv hl lo]
    apply (integrable_withDensity_iff_integrable_smul' m (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).mpr
    simpa only [hpos,smul_eq_mul] using inte
  · intro B hb
    rw [(boundary_word_integral A H inv hl lo w z hb).2, factor_eq_kernel A H inv hl lo,
      setIntegral_withDensity_eq_setIntegral_toReal_smul m (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _ hb]
    simp only [pr,hpos,smul_eq_mul]

private theorem terms_density {p d} (A H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    (L:Terms p) (cap:∀t∈L,weight t.2≤d) :
    ∃P:RealSourcePoly p,P.totalDegree≤d ∧ Integrable (fun y=>MvPolynomial.eval y P) (factorLaw A) ∧
    ∀ B:Set (Vec p),MeasurableSet B→
    (L.map (fun t=>t.1*evalWord (gaussianBoundary A B) t.2 0)).sum=∫y in B,MvPolynomial.eval y P ∂factorLaw A :=by
  induction L with
  | nil=>refine ⟨0,by simp,by simp,by simp⟩
  | cons a L ih=>
    obtain ⟨P,pd,pi,pe⟩:=polynomial_word_measure A H sym inv hl lo a.2
    obtain ⟨Q,qd,qi,qe⟩:=ih (fun _ he=>cap _ (List.mem_cons_of_mem _ he))
    have deg : (MvPolynomial.C a.1*P).totalDegree≤d:=
      (MvPolynomial.totalDegree_mul ..).trans (by simpa using pd.trans (cap _ List.mem_cons_self))
    have ev (y:Vec p): MvPolynomial.eval y (MvPolynomial.C a.1*P+Q)=a.1*MvPolynomial.eval y P+MvPolynomial.eval y Q:=by simp
    refine ⟨MvPolynomial.C a.1*P+Q,(MvPolynomial.totalDegree_add ..).trans (max_le deg qd),by simpa only [ev] using (pi.const_mul a.1).add qi,?_⟩
    intro B hb;simp only [List.map_cons,List.sum_cons,ev,pe B hb,qe B hb,integral_add (pi.const_mul _).restrict qi.restrict,integral_const_mul]

/-- The structure assertion of Theorem 2.5. The actual jth Edgeworth coefficient,
on every Borel set simultaneously, is integration of a single real polynomial of total
degree at most 3j against N(0,AAᵀ). -/
theorem edgeworth_coefficient_polynomial_density {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (std:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (s j:ℕ) :
    ∃ W:RealSourcePoly p,W.totalDegree≤3*j ∧ Integrable (fun y=>MvPolynomial.eval y W) (factorLaw A) ∧
      ∀B: Set (Vec p),MeasurableSet B→signedCoefficient P A B s j=∫y in B,MvPolynomial.eval y W ∂factorLaw A :=by
  let R:=A*A.transpose
  obtain ⟨inv,sym,low,_,_⟩:=population_precision P A hk hK std sp fac
  exact terms_density A R⁻¹ sym inv (inv_pos.mpr hK) low _ (CoefficientDegree.edgeJet_degree P s j)
end SelfNormalized.CutProjection
end
end
