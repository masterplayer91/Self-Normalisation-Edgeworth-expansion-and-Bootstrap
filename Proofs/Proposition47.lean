import NativeSignedRate
import NativeScalarWindow
import IndependentOrientation

/-!
# Proposition 4.7. Failure of second-order accuracy with Gaussian multipliers

Lean 4.19.0 with mathlib v4.19.0. Compile from Empirical with the checked imports.
The existing wild definitions use the actual conditional quantiles and actual refits.
The additional procedure cc uses a fixed centered empirical denominator.

Main results in SelfNormalized.Prop47
* finite_deficit and median_coverage_eq
* proposition_4_7_i (common positive median limit for three rules)
* proposition_4_7_ii (every fixed significance level with a fixed denominator)
* uniform_obstruction (every constant strictly below the limit)
-/

/-! Proposition 4.7. The fixed-denominator multiplier fit and its lower quantiles. -/
open MeasureTheory ProbabilityTheory Filter Set SelfNormalized
open SelfNormalized.Experiments SelfNormalized.GaussianMedian SelfNormalized.ScalarEdgeworth
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Prop47
set_option maxHeartbeats 1500000
variable {n : ℕ}

open ShiftedInversion
abbrev residual (x : Rows n 1) := fun i => centered x i 0
def lengthR (r : Fin n → ℝ) := Real.sqrt (∑ i, (r i)^2)
def ccRoot (r w : Fin n → ℝ) := (∑ i, w i*r i) / lengthR r
def ccCDF (r : Fin n → ℝ) (t : ℝ) :=
  (weights n).real {w | ccRoot r w ≤ t}
def ccCutoff (x : Rows n 1) (a : ℝ) := sInf {t : ℝ | a ≤ ccCDF (residual x) t}
def cc (x : Rows n 1) (a : ℝ) : Prop := maximum .upper x ≤ ccCutoff x a
def single (x : Rows n 1) (a : ℝ) : Prop := wildSingle gaussianWeight .upper x a
def nested (η : ℝ) (x : Rows n 1) (a : ℝ) : Prop := wildDouble gaussianWeight .upper x η a

theorem length_pos {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) : 0 < lengthR r := by
  obtain ⟨i,hi⟩ := hr
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _=>sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩)

theorem normalLaw {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) :
    MeasurePreserving (ccRoot r) (weights n) (gaussianReal 0 1) := by
  have hm : Measurable (ccRoot r) := by unfold ccRoot; fun_prop
  have hl := length_pos hr
  have hs : (lengthR r)^2 = ∑ i,(r i)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine ⟨hm,?_⟩
  change (freq n).map (ccRoot r) = _
  apply Measure.ext_of_charFun
  funext t
  let v := fun i => t/lengthR r*r i
  have nv : dot v v = t^2 := by
    unfold dot
    simp only [v, ←sq, mul_pow, ←Finset.mul_sum, ←hs,div_pow]
    field_simp
  have g := gaussian_kernel_fourier v
  rw [nv] at g
  change (∫ w,Complex.exp (((dot v w:ℝ):ℂ)*Complex.I) ∂freq n) = _ at g
  rw [charFun_apply_real, integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) _ from (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) by fun_prop).aestronglyMeasurable),charFun_gaussianReal]
  refine Eq.trans ?_ (g.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    have d : dot v w = ccRoot r w * t := by
      simp only [dot,v,ccRoot, Finset.sum_div,Finset.sum_mul]
      apply Finset.sum_congr rfl; intros; ring
    simp [d, mul_comm]
  · rw [Complex.ofReal_exp];congr 1;push_cast;ring

theorem phiStrict : StrictMono gaussianCdf := strictMono_of_deriv_pos fun x => by
  rw [(cdf_derivative x).deriv]; exact gaussianPDFReal_pos 0 1 x one_ne_zero

theorem ccCDF_eq {r : Fin n → ℝ} (hr : ∃ i,r i ≠ 0) (t : ℝ) :
    ccCDF r t = gaussianCdf t :=
  (normalLaw hr).measureReal_preimage (s:=Iic t) measurableSet_Iic.nullMeasurableSet

theorem actualCutoff {x : Rows n 1} (hr : ∃ i, residual x i ≠ 0) (z : ℝ) :
    ccCutoff x (gaussianCdf z) = z := by
  unfold ccCutoff
  simp only [ccCDF_eq hr,phiStrict.le_iff_le]
  exact csInf_Ici

theorem phiHalf : gaussianCdf 0 = 1/2 := by
  have h := CentralCube.scalar_reflection
  have eq : (gaussianReal 0 1).real (Ici 0) = gaussianCdf 0 := by
    simpa [gaussianCdf,Measure.real,neg_Iic] using
      (h.measureReal_preimage (s:=Iic 0) measurableSet_Iic.nullMeasurableSet)
  haveI : NoAtoms (gaussianReal 0 1) := ⟨fun x => gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton x)⟩
  have hh := measureReal_compl (μ:=gaussianReal 0 1) (measurableSet_Iic (a:=(0:ℝ)))
  rw [compl_Iic,measureReal_univ_eq_one,measureReal_congr Ioi_ae_eq_Ici,eq] at hh
  change gaussianCdf 0 = 1-gaussianCdf 0 at hh
  linarith

theorem ccMedian (x : Rows n 1) : ccCutoff x (1/2) = 0 := by
  by_cases h : ∃ i, residual x i ≠ 0
  · rw [←phiHalf];exact actualCutoff h _
  push_neg at h
  have zs : {t : ℝ | 1/2 ≤ ccCDF (residual x) t} = Ici 0 := by
    ext t
    change (1/2 ≤ ccCDF (residual x) t) ↔ 0 ≤ t
    by_cases ht : 0 ≤ t
    · norm_num [ccCDF,ccRoot,h,ht,weights,CentralCube.stdNormal,Measure.real]
    · norm_num [ccCDF,ccRoot,h,ht,Measure.real]
  unfold ccCutoff;rw [zs,csInf_Ici]

theorem ccMedian_event [NeZero n] (x : Rows n 1) :
    cc x (1/2) ↔ single x (1/2) := by
  change (maximum .upper x ≤ ccCutoff x (1/2)) ↔
    maximum .upper x ≤ cutoff (wild gaussianWeight) .upper x (1/2)
  rw [ccMedian,(ordinary_median x).2]
end SelfNormalized.Prop47
end

/-! Strictness below the median for the actual two-level wild fit. -/
open MeasureTheory ProbabilityTheory Filter Set SelfNormalized
open SelfNormalized.Experiments SelfNormalized.GaussianMedian SelfNormalized.ScalarEdgeworth
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Prop47
set_option maxHeartbeats 1500000
variable {n : ℕ}

local instance (m : ℕ) : IsProbabilityMeasure (weights m) := by
  unfold weights CentralCube.stdNormal; infer_instance

private theorem box {ε : ℝ} (hp : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ (weights n).real {w | L < ‖w‖} < ε := by
  let A := fun L : ℝ => {w : Fin n → ℝ | ‖w‖ ≤ L}
  have m : Monotone A := fun _ _ h _ hw => le_trans hw h
  have u : (⋃ L, A L) = univ := eq_univ_of_forall (fun w => mem_iUnion.mpr ⟨‖w‖,le_refl ‖w‖⟩)
  have h := tendsto_measure_iUnion_atTop (μ:=weights n) m
  rw [u,measure_univ] at h
  have p := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at p
  obtain ⟨L,lp,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (p.eventually (lt_mem_nhds (show 1-ε<1 by linarith)))).exists
  have eq : {w : Fin n → ℝ | L < ‖w‖} = (A L)ᶜ := by ext w; simp [A]
  refine ⟨L,lp,?_⟩
  rw [eq,measureReal_compl (show MeasurableSet (A L) from measurableSet_le measurable_id.norm measurable_const),
    measureReal_univ_eq_one]
  change 1-ε < (weights n).real (A L) at hm
  linarith

private theorem comparison {r w : Fin n → ℝ} {L t : ℝ}
    (hr : ∃ i, r i ≠ 0) (hl : 0 < L) (ht : t < 0)
    (hw : ‖w‖ ≤ L) (hf : ccRoot r w ≤ t) :
    weightedRoot r w ≤ t / L := by
  let v := fun i => w i*r i
  have hp := length_pos hr
  have u : ∑ i,v i ≤ t * lengthR r := (div_le_iff₀ hp).mp hf
  have neg := lt_of_le_of_lt u (mul_neg_of_neg_of_pos ht hp)
  have hv : ∃ i,v i ≠ 0 := by
    by_contra! h
    simp [h] at neg
  have bound : lengthR v ≤ L*lengthR r := by
    unfold lengthR
    rw [←Real.sqrt_sq hl.le,←Real.sqrt_mul (sq_nonneg L),Finset.mul_sum]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    have le : |w i| ≤ L := (norm_le_pi_norm w i).trans hw
    dsimp [v]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (le.trans (le_abs_self _))) (sq_nonneg _)
  change (∑ i,v i)/lengthR v ≤ t/L
  rw [div_le_div_iff₀ (length_pos hv) hl]
  nlinarith [mul_le_mul_of_nonneg_right u hl.le,mul_le_mul_of_nonpos_left bound ht.le]

theorem uniform_inner_cutoff [NeZero n] {b : ℝ} (bp : 0 < b) (bu : b < 1/2) :
    ∃ d : ℝ, d < 0 ∧ ∀ y : Rows n 1, (∃ i,residual y i ≠ 0) →
      cutoff (wild gaussianWeight) .upper y b ≤ d := by
  have ev : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), b < gaussianCdf t :=
    ((cdf_derivative 0).continuousAt.continuousWithinAt.tendsto).eventually
      (lt_mem_nhds (by rw [phiHalf];exact bu))
  obtain ⟨t,ht,good⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and ev).exists
  change t < 0 at ht
  obtain ⟨L,lp,tail⟩ := box (n:=n) (sub_pos.mpr good)
  let d := t/L
  refine ⟨d,div_neg_of_neg_of_pos ht lp,?_⟩
  intro y hy
  let r := residual y
  have low : BddBelow {s : ℝ | b ≤ wild gaussianWeight y {x | maximum .upper x ≤ s}} := by
    refine ⟨-Real.sqrt n, fun s hs => le_of_not_gt fun g => ?_⟩
    have e : {x : Rows n 1 | maximum .upper x ≤ s} = ∅ := by
      ext x; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      change Student.selfRoot (fun i=>x i 0) ≤ s → False
      have h := Student.selfRoot_support (NeZero.pos n) (fun i=>x i 0)
      have hl := Real.le_sqrt_of_sq_le (x := -(Student.selfRoot (fun i=>x i 0))) (by simpa using h)
      intro lo; linarith
    change b ≤ wild gaussianWeight y {x | maximum .upper x ≤ s} at hs
    rw [e] at hs
    simpa [wild] using bp.trans_le hs
  apply csInf_le low
  change b ≤ (weights n).real {w | weightedRoot r w ≤ d}
  have sub : {w | ccRoot r w ≤ t} ⊆ {w | weightedRoot r w ≤ d} ∪ {w | L < ‖w‖} := by
    intro w hw
    rcases le_or_gt ‖w‖ L with h | h
    · exact Or.inl (comparison hy lp ht h hw)
    · exact Or.inr h
  have g := (measureReal_mono (μ:=weights n) sub).trans (measureReal_union_le _ _)
  have e : (weights n).real {w | ccRoot r w ≤ t} = gaussianCdf t := ccCDF_eq hy _
  rw [e] at g
  linarith


theorem strict_below [NeZero n] (x : Rows n 1) (hr : ∃ i,residual x i ≠ 0)
    {b : ℝ} (bp : 0 < b) (bu : b < 1/2) :
    outerCoverage (wild gaussianWeight) .upper x b < 1/2 := by
  obtain ⟨d,hd,bd⟩ := uniform_inner_cutoff (n:=n) bp bu
  let r := residual x
  let v := fun i => (r i)^2
  have hv : ∃ i, v i ≠ 0 := by
    obtain ⟨i,hi⟩ := hr; exact ⟨i,pow_ne_zero _ hi⟩
  let E := ccRoot v ⁻¹' ({0}:Set ℝ)
  have en : (weights n).real E = 0 := by
    have no : (gaussianReal 0 1) {0} = 0 :=
      gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton _)
    unfold E
    rw [(normalLaw hv).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet]
    simp [Measure.real,no]
  have rs : ∑ i,r i = 0 := by
    simp only [r,residual,centered,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
  let y := fun w => weighted (centered x) w
  let A := {w | maximum .upper (y w) ≤ cutoff (wild gaussianWeight) .upper (y w) b}
  let B := {w | weightedRoot r w ≤ d}
  have sub : A ⊆ B ∪ E := by
    intro w hw
    by_cases hy : ∃ i, residual (y w) i ≠ 0
    · exact Or.inl (le_trans (show maximum .upper (y w) ≤ _ from hw) (bd (y w) hy))
    push_neg at hy
    right
    change (∑ i,w i*v i)/lengthR v = 0
    let m := (∑ k, y w k 0) / (n:ℝ)
    have eq : ∀ i, w i * v i = m * r i := by
      intro i
      have e : w i*r i = m := sub_eq_zero.mp (hy i)
      dsimp only [v];rw [sq,←mul_assoc,e]
    simp_rw [eq]
    rw [←Finset.mul_sum,rs,mul_zero,zero_div]
  change (weights n).real A < 1/2
  have p := (measureReal_mono (μ:=weights n) sub).trans (measureReal_union_le _ _)
  rw [en,add_zero] at p
  apply lt_of_le_of_lt p
  by_contra! q
  have nz := (ordinary_median x).2
  have bound : BddBelow {t : ℝ | 1/2 ≤ wild gaussianWeight x {z | maximum .upper z ≤ t}} := by
    refine ⟨-Real.sqrt n, fun s hs => le_of_not_gt fun g => ?_⟩
    have e : {z : Rows n 1 | maximum .upper z ≤ s} = ∅ := by
      ext z; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      change Student.selfRoot (fun i=>z i 0) ≤ s → False
      have h := Student.selfRoot_support (NeZero.pos n) (fun i=>z i 0)
      have hl := Real.le_sqrt_of_sq_le (x := -(Student.selfRoot (fun i=>z i 0))) (by simpa using h)
      intro lo; linarith
    change 1/2 ≤ wild gaussianWeight x {z | maximum .upper z ≤ s} at hs
    rw [e] at hs
    norm_num [wild] at hs
  exact (not_le_of_gt hd) (nz ▸ (show cutoff (wild gaussianWeight) .upper x (1/2) ≤ d from csInf_le bound q))

theorem nestedMedian_event [NeZero n] {η : ℝ} (ep : 0 < η) (eu : η ≤ 1/2) (x : Rows n 1) :
    nested η x (1/2) ↔ single x (1/2) := by
  let K : Resampling n 1 := wild gaussianWeight
  let H := {b ∈ Icc (η/2) (1-η/2) | (1/2:ℝ) ≤ outerCoverage K .upper x b}
  have mid : (1/2 : ℝ) ∈ H := by
    refine ⟨⟨by linarith, by linarith⟩,?_⟩
    unfold outerCoverage
    have hq (y : Rows n 1) : cutoff K .upper y (1/2) = 0 := (ordinary_median y).2
    simp only [hq]; exact (ordinary_median x).1
  have eq : calibratedLevel K .upper x η (1/2) = sInf H := dif_pos ⟨_,mid⟩
  change (maximum .upper x ≤ cutoff K .upper x (calibratedLevel K .upper x η (1/2))) ↔
    (maximum .upper x ≤ cutoff K .upper x (1/2))
  rw [eq]
  have hl : η/2 ≤ sInf H := le_csInf ⟨_,mid⟩ fun _ h => h.1.1
  have hu := csInf_le (show BddBelow H from ⟨η/2,fun _ h => h.1.1⟩) mid
  by_cases hr : ∃ i, residual x i ≠ 0
  · have level : sInf H = 1/2 := by
      apply le_antisymm hu
      apply le_csInf ⟨_,mid⟩
      intro b hb
      exact le_of_not_gt fun lt => (not_le_of_gt (strict_below x hr ((half_pos ep).trans_le hb.1.1) lt)) hb.2
    rw [level]
  push_neg at hr
  have ze (w : Fin n → ℝ) : maximum .upper (weighted (centered x) w) = 0 := by
    change weightedRoot (residual x) w = 0
    simp [weightedRoot,hr]
  have zs : {t : ℝ | sInf H ≤ K x {z | maximum .upper z ≤ t}} = Ici 0 := by
    ext t
    change (sInf H ≤ (weights n).real {w | maximum .upper (weighted (centered x) w) ≤ t}) ↔ 0 ≤ t
    by_cases ht : 0 ≤ t <;> simp [ze,ht] <;> linarith
  have z : cutoff K .upper x (sInf H) = 0 := by unfold cutoff; rw [zs,csInf_Ici]
  rw [z,show cutoff K .upper x (1/2) = 0 from (ordinary_median x).2]
end SelfNormalized.Prop47
end

/-! The law X = 1 − Exp(1) satisfies all scalar assumptions. -/
open MeasureTheory ProbabilityTheory Filter Set SelfNormalized
open SelfNormalized.Experiments SelfNormalized.GaussianMedian SelfNormalized.ScalarEdgeworth
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Prop47
set_option maxHeartbeats 1500000
variable {n : ℕ}

open Specification IndependentExpansion TwoTermProducts
abbrev P := (expRows : Measure (Vec 1))
local instance : IsProbabilityMeasure P := expRows.2
abbrev marginal := P.map (fun y => y 0)
local instance : IsProbabilityMeasure marginal := isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable
theorem coord : MeasurePreserving (fun y : Vec 1 => y 0) P marginal :=
  ⟨measurable_pi_apply _,rfl⟩

theorem noAtomsRow : NoAtoms P := by
  constructor
  intro x
  let f := fun t : ℝ => fun _ : Fin 1 => 1-t
  change ((expMeasure 1).map f) {x} = 0
  rw [Measure.map_apply (show Measurable f by dsimp [f];fun_prop) (measurableSet_singleton _)]
  have a : expMeasure 1 ≪ volume := withDensity_absolutelyContinuous _ _
  apply a
  apply measure_mono_null _ (measure_singleton (1-x 0))
  intro t ht
  change f t = x at ht
  have eq := congrFun ht 0
  change 1-t = x 0 at eq
  exact (show t=1-x 0 by linarith)

theorem nonconstant (m : ℕ) :
    ∀ᵐ x : Rows (m+2) 1 ∂Measure.pi (fun _ => P), ∃ i,residual x i ≠ 0 := by
  haveI := noAtomsRow
  let μ := Measure.pi (fun _:Fin (m+1) => P)
  have a : ∀ᵐ z : Vec 1 × Rows (m+1) 1 ∂P.prod μ, z.2 0 ≠ z.1 := by
    have g : Measurable (fun z : Vec 1 × Rows (m+1) 1 => z.2 0) := by fun_prop
    have d : MeasurableSet {z : Vec 1 × Rows (m+1) 1 | z.2 0 ≠ z.1} := (measurableSet_eq_fun g measurable_fst).compl
    apply (Measure.ae_prod_iff_ae_ae (p:=fun z : Vec 1 × Rows (m+1) 1 => z.2 0 ≠ z.1) d).mpr
    exact ae_of_all _ fun t => Measure.ae_eval_ne (fun _:Fin (m+1) => P) 0 t
  have h := (measurePreserving_piFinSuccAbove (fun _:Fin (m+2)=>P) 0).quasiMeasurePreserving.ae a
  filter_upwards [h] with x hx
  apply Classical.byContradiction
  intro bad
  push_neg at bad
  apply hx
  funext j
  have k : j = 0 := Subsingleton.elim _ _
  subst j
  change x ((0:Fin (m+2)).succAbove 0) 0 = x 0 0
  exact (sub_eq_zero.mp (bad _)).trans (sub_eq_zero.mp (bad _)).symm

theorem cc_coverage (hn : 2 ≤ n) (z : ℝ) :
    coverage expRows (@cc n) (gaussianCdf z) = Fcdf n marginal z := by
  have clean : ∀ᵐ x : Rows n 1 ∂Measure.pi (fun _ => P), ∃ i,residual x i ≠ 0 := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ,n=m+2 := ⟨n-2,by omega⟩
    subst n; exact nonconstant m
  have mp := measurePreserving_pi (fun _:Fin n=>P) (fun _=>marginal) (fun _=>coord)
  have mr : Measurable (Student.selfRoot (n:=n)) := by
    unfold Student.selfRoot Student.total Student.sumsq; fun_prop
  unfold Fcdf scalarMass
  rw [←mp.measureReal_preimage (mr measurableSet_Iic).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [clean] with x hx
  change (maximum .upper x ≤ ccCutoff x (gaussianCdf z)) = (Student.selfRoot (fun i=>x i 0) ≤ z)
  rw [actualCutoff hx];rfl

def M4 := ∫ x : Vec 1, |x 0|^(4:ℝ) ∂P
def rho := 1-Real.exp (-9)/8

theorem model : 0 ≤ M4 ∧ momentBound expRows 4 M4 ∧ standardRows expRows ∧
    projectedGap expRows 1 32 rho ∧ 0 ≤ rho ∧ rho < 1 := by
  have pp := Real.exp_pos (-9)
  have pu := Real.exp_le_one_iff.mpr (show (-9:ℝ) ≤ 0 by norm_num)
  refine ⟨integral_nonneg (fun _ => by positivity),?_,?_,?_,by unfold rho;linarith,by unfold rho;linarith⟩
  · intro j
    have k : j = 0 := Subsingleton.elim _ _
    subst j
    refine ⟨?_,le_rfl⟩
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num]
    simp only [Real.rpow_natCast]; exact witness_abs_moments 4
  · intro j
    have k : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨witness_moments.1,by simpa only [correl,pow_two] using witness_moments.2.1⟩
  · intro J Jn _ u v hv
    have eq : J = {0} := by
      obtain ⟨i,hi⟩ := Jn
      ext j
      rw [Finset.mem_singleton]
      have a : j = i := Subsingleton.elim _ _
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ => a.symm ▸ hi⟩
    subst J
    simp only [Finset.sum_singleton] at hv ⊢
    simp_rw [mul_comm Complex.I]
    exact exponential_joint_cramer _ _ (by linarith)

theorem skew : scalarSkew marginal = -2 := by
  unfold scalarSkew marginal
  rw [integral_map coord.measurable.aemeasurable (by fun_prop)]
  exact witness_moments.2.2

theorem scalar_estimate :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n →
    marginalRelative n marginal true 4 C c ∧
    marginalRelative n (IndependentExpansion.reflected marginal) false 4 C c := by
  obtain ⟨m0,mo,st,gap,rn,ru⟩ := model
  obtain ⟨C,c,Cp,cp,input⟩ := rowInputOfNative (q:=4) (by norm_num) m0
    (AdaptiveRestore.raw_relative (b:=32) (ρ₀:=rho) (ρ:=(1+rho)/2)
      (by norm_num) le_rfl m0 (by norm_num) rn (by linarith) (by linarith))
  refine ⟨C,c,Cp,cp,fun n hn => ⟨rowInput_marginal input hn expRows 0 _ coord st mo gap true,?_⟩⟩
  let Q := PhysicalTail.reflected expRows
  obtain ⟨rm,rs,rg,_⟩ := PhysicalTail.reflected_assumptions expRows mo st gap false (by simp)
  have pm : MeasurePreserving (fun y:Vec 1=>y 0) (Q:Measure (Vec 1))
      (IndependentExpansion.reflected marginal) := by
    refine ⟨measurable_pi_apply 0,?_⟩
    change (P.map Neg.neg).map (fun y=>y 0)=(P.map (fun y=>y 0)).map Neg.neg
    rw [Measure.map_map (measurable_pi_apply 0) measurable_neg]
    exact (Measure.map_map (μ:=P) (f:=fun x:Vec 1=>x 0) (g:=fun y:ℝ=> -y) measurable_neg (measurable_pi_apply 0)).symm
  exact rowInput_marginal input hn Q 0 _ pm rs rm rg false
end SelfNormalized.Prop47
end

/-! Every fixed threshold z, hence every fixed Gaussian level. -/
open MeasureTheory ProbabilityTheory Filter Set SelfNormalized
open SelfNormalized.Experiments SelfNormalized.GaussianMedian SelfNormalized.ScalarEdgeworth
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Prop47
set_option maxHeartbeats 1500000
variable {n : ℕ}

open Specification IndependentExpansion TwoTermProducts
local instance : IsProbabilityMeasure P := expRows.2
local instance : IsProbabilityMeasure marginal := isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable

def coefficient (z : ℝ) : ℝ := (1+2*z^2)*density z/3

theorem coefficient_pos (z : ℝ) : 0 < coefficient z := by
  unfold coefficient
  have p : 0 < density z := gaussianPDFReal_pos 0 1 z one_ne_zero
  positivity

theorem grows : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop

theorem cc_error (z : ℝ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
    |coverage expRows (@cc n) (gaussianCdf z) - gaussianCdf z +
      coefficient z / Real.sqrt n| ≤ K / n := by
  obtain ⟨C,c,Cp,cp,h⟩ := scalar_estimate
  have U : ∀ n : ℕ, rowU 4 n = (n:ℝ)⁻¹ := by
    intro n;unfold rowU;norm_num
  have ev1 : Tendsto (fun n : ℕ => rowU 4 n * (1+|z|)^(4:ℝ)) atTop (𝓝 0) := by
    simp_rw [U]
    simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const ((1+|z|)^(4:ℝ)))
  have ev2 : Tendsto (fun n : ℕ => rowW 1 n * (1+|z|)^3) atTop (𝓝 0) := by
    simpa only [rowW,one_div,zero_mul] using (grows.inv_tendsto_atTop.mul_const ((1+|z|)^3))
  refine ⟨C*((1+|z|)^(4:ℝ)+4*(1+|z|)^6)*Gtail z,?_⟩
  filter_upwards [eventually_ge_atTop 2,ev1.eventually (gt_mem_nhds cp),ev2.eventually (gt_mem_nhds cp)]
    with n n2 e1 e2
  rw [cc_coverage n2]
  obtain ⟨p,m⟩ := h n (by omega)
  have core (a : Measure ℝ) (strict : Bool) (s : marginalRelative n a strict 4 C c)
      (g : (scalarSkew a)^2=4) (x:ℝ) (xn:0≤x) (xu:x≤|z|) :
      |scalarMass n a (if strict then Ioi x else Ici x)-(1-gaussianCdf x)+
          (Real.sqrt (n:ℝ))⁻¹*skewFace (scalarSkew a) x|≤
        rowBudget 4 (C*(n:ℝ)⁻¹) (C*(4/n)) 0 x*(1-gaussianCdf x) := by
    have u : rowU 4 n*(1+x)^(4:ℝ)≤c :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
        (add_le_add_left xu 1) (by norm_num : (0:ℝ) ≤ 4)) (by rw [U]; positivity)) e1.le
    have w : rowW 1 n*(1+x)^3≤c :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (add_le_add_left xu 1) 3) (by unfold rowW; positivity)) e2.le
    apply (s x xn u (fun _=>w)).trans_eq
    rw [rowBudget,rowV,U,g,abs_of_nonneg xn];ring
  have p1 := core _ _ p (by rw [skew]; norm_num)
  have m1 := core _ _ m (by unfold scalarSkew;rw [reflectCubic];change (-scalarSkew marginal)^2 = 4;rw [skew];norm_num)
  have d := scalarToCDF (n:=n) marginal (q:=4) (u:=C*(n:ℝ)⁻¹) (v:=C*(4/n)) (H:=|z|)
    p1 m1 z le_rfl
  change |Fcdf n marginal z - gaussianCdf z -
    (Real.sqrt (n:ℝ))⁻¹*skewFace (scalarSkew marginal) z| ≤ _ at d
  rw [skew,skewFace,rowBudget] at d
  unfold coefficient
  convert d using 1 <;> ring_nf

def signed (decision : ∀ {m : ℕ}, Rows m 1 → ℝ → Prop) (a : ℝ) (m : ℕ) :=
  coverage expRows (@decision m) a - a

theorem cc_signed (z : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n * signed (@cc) (gaussianCdf z) n)
      atTop (𝓝 (-coefficient z)) := by
  obtain ⟨K,h⟩ := cc_error z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_const_nhds (x:=K)).div_atTop grows)
  filter_upwards [h,eventually_gt_atTop 0] with n en hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp := Real.sqrt_pos.mpr np
  have r2 := Real.sq_sqrt np.le
  rw [Real.norm_eq_abs,sub_neg_eq_add]
  unfold signed
  have q := mul_le_mul_of_nonneg_left en rp.le
  rw [←abs_of_pos rp, ←abs_mul,abs_of_pos rp] at q
  convert q using 1
  · congr 1;field_simp;ring
  · field_simp; nlinarith [congrArg (fun u:ℝ => K*u) r2]

theorem cc_fixed_level (z : ℝ) :
    0 < coefficient z ∧ Tendsto
      (fun n : ℕ => Real.sqrt n * |coverage expRows (@cc n) (gaussianCdf z) - gaussianCdf z|)
      atTop (𝓝 (coefficient z)) := by
  refine ⟨coefficient_pos _,?_⟩
  simpa only [signed,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_neg,
    abs_of_pos (coefficient_pos z)] using (cc_signed z).abs

end SelfNormalized.Prop47
end

/-! Proposition 4.7. Scalar, one-sided coverage at exact conditional lower quantiles.
The signed rejection excess at level alpha is minus the signed acceptance error at 1-alpha.
We prove equality of all three median decisions and a positive limit for every fixed
level with the fixed empirical denominator. -/
open MeasureTheory ProbabilityTheory Filter Set SelfNormalized
open SelfNormalized.Experiments SelfNormalized.GaussianMedian SelfNormalized.ScalarEdgeworth
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Prop47
set_option maxHeartbeats 1500000
variable {n : ℕ}

def medianCoefficient := 1/(3*Real.sqrt (2*Real.pi))
def sizeExcess (test : Rows n 1 → ℝ → Prop) (α : ℝ) :=
  (1-coverage expRows test (1-α))-α

theorem median_coverage_eq [NeZero n] {η : ℝ} (ep : 0 < η) (eu : η ≤ 1/2) :
    coverage expRows (@nested n η) (1/2) = coverage expRows (@single n) (1/2) ∧
    coverage expRows (@single n) (1/2) = coverage expRows (@cc n) (1/2) := by
  have e : {x : Rows n 1 | nested η x (1/2)} = {x | single x (1/2)} := by
    ext x;exact nestedMedian_event ep eu x
  have d : {x : Rows n 1 | single x (1/2)} = {x | cc x (1/2)} := by
    ext x;exact (ccMedian_event x).symm
  unfold coverage;rw [e,d];exact ⟨rfl,rfl⟩

theorem finite_deficit {η : ℝ} (ep : 0 < η) (eu : η ≤ 1/2) (hn : 4 ≤ n) :
    coverage expRows (@nested n η) (1/2) = coverage expRows (@single n) (1/2) ∧
    coverage expRows (@single n) (1/2) = coverage expRows (@cc n) (1/2) ∧
    coverage expRows (@cc n) (1/2) + Real.exp (-5)/6/Real.sqrt n ≤ 1/2 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨a,b⟩ := median_coverage_eq (n:=m+1) ep eu
    refine ⟨a,b,?_⟩
    rw [←b,Nat.cast_succ]
    exact (gaussian_wild_obstruction hn ep eu).2.1

def medianLimit (test : ∀ {m : ℕ}, Rows m 1 → ℝ → Prop) :=
    Tendsto (fun m : ℕ => Real.sqrt m * |coverage expRows (@test m) (1/2) - 1/2|)
      atTop (𝓝 medianCoefficient)

theorem medianCoefficient_pos : 0 < medianCoefficient := by unfold medianCoefficient; positivity

theorem proposition_4_7_i {η : ℝ} (ep : 0 < η) (eu : η ≤ 1/2) :
    0 < medianCoefficient ∧ medianLimit (@single) ∧
      medianLimit (fun {m} => @nested m η) ∧ medianLimit (@cc) := by
  have h : medianLimit (@cc) := by
    have pr : coefficient 0 = medianCoefficient := by
      rw [coefficient,density_closed,medianCoefficient]
      norm_num;ring
    have h := (cc_fixed_level 0).2
    rw [phiHalf,pr] at h
    exact h
  refine ⟨medianCoefficient_pos,?_,?_,h⟩
  · unfold medianLimit at *
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    letI : NeZero m := ⟨hm.ne'⟩
    rw [(median_coverage_eq (n:=m) ep eu).2]
  · unfold medianLimit at *
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    letI : NeZero m := ⟨hm.ne'⟩
    rw [(median_coverage_eq (n:=m) ep eu).1,(median_coverage_eq (n:=m) ep eu).2]

theorem quantile_exists {a : ℝ} (ap : 0 < a) (au : a < 1) :
    ∃! z, gaussianCdf z = a := by
  have hc := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) univ)).comp
    (tendsto_measure_Iic_atTop (gaussianReal 0 1))
  have top : Tendsto gaussianCdf atTop (𝓝 1) := by
    simpa [gaussianCdf,Function.comp_def] using hc
  obtain ⟨x,hx,hu,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((top.eventually (lt_mem_nhds au)).and (top.eventually (lt_mem_nhds (show 1-a<1 by linarith))))).exists
  have co : Continuous gaussianCdf := continuous_iff_continuousAt.mpr fun z => (cdf_derivative z).continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show -x ≤ x by linarith) co.continuousOn
    (show a ∈ Icc (gaussianCdf (-x)) (gaussianCdf x) from
      ⟨by rw [IndependentExpansion.GcdfNeg];linarith, hu.le⟩)
  exact ⟨z,hz,fun y hy => phiStrict.injective (hy.trans hz.symm)⟩

/-- For every fixed alpha in (0,1) the actual one-sided rejection excess has a
strictly positive signed limit after multiplication by sqrt(n). -/
theorem proposition_4_7_ii (α : ℝ) (ap : 0 < α) (au : α < 1) :
    ∃ z, gaussianCdf z = 1-α ∧ 0 < coefficient z ∧
      Tendsto (fun n : ℕ => Real.sqrt n * sizeExcess (@cc n) α) atTop (𝓝 (coefficient z)) ∧
      Tendsto (fun n : ℕ => Real.sqrt n * |coverage expRows (@cc n) (1-α) - (1-α)|)
        atTop (𝓝 (coefficient z)) := by
  obtain ⟨z,hz,_⟩ := quantile_exists (a:=1-α) (by linarith) (by linarith)
  refine ⟨z,hz,coefficient_pos z,?_,by rw [←hz];exact (cc_fixed_level z).2⟩
  have h := (cc_signed z).neg
  rw [neg_neg,hz] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by dsimp only [sizeExcess,signed];ring

theorem uniform_obstruction {η c : ℝ} (ep : 0 < η) (eu : η ≤ 1/2) (hc : c < medianCoefficient) :
    ∀ᶠ n : ℕ in atTop,
      c < Real.sqrt n * uniformError expRows (@single n) η ∧
      c < Real.sqrt n * uniformError expRows (@nested n η) η ∧
      c < Real.sqrt n * uniformError expRows (@cc n) η := by
  have aux (T : ∀ {m : ℕ}, Rows m 1 → ℝ → Prop) (h : medianLimit (@T)) :
      ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * uniformError expRows (@T n) η := by
    unfold medianLimit at h
    filter_upwards [h.eventually (lt_mem_nhds hc)] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (median_le_uniform (@T n) ep eu) (Real.sqrt_nonneg _))
  obtain ⟨_,s,d,g⟩ := proposition_4_7_i ep eu
  exact (aux (@single) s).and ((aux (fun {m} => @nested m η) d).and (aux (@cc) g))

end SelfNormalized.Prop47
end

section
open SelfNormalized.Prop47
#check finite_deficit
#check proposition_4_7_i
#check proposition_4_7_ii
#check uniform_obstruction
#print axioms SelfNormalized.Prop47.proposition_4_7_i
#print axioms SelfNormalized.Prop47.proposition_4_7_ii
#print axioms SelfNormalized.Prop47.finite_deficit
#print axioms SelfNormalized.Prop47.uniform_obstruction
#print axioms SelfNormalized.GaussianMedian.gaussian_wild_median_expansion

open Lean in
run_cmd
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (nm, ci) =>
    if `SelfNormalized.Prop47 |>.isPrefixOf nm then
      match ci with
      | .thmInfo _ => some nm
      | _ => none
    else none
  let (_, report) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom dependency {ax}"
  logInfo m!"Proposition 4.7 dependency audit passed for {names.length} theorem declarations."
end
