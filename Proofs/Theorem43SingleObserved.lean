import Theorem43SingleInformation

/-!
# Theorem 4.3 — ordinary single wild bootstrap for the absolute maximum

The same data supply the statistic and its conditional left quantile. One
multiplier acts on each centered row and each denominator is recomputed.
All new declarations are in SelfNormalized.WildCube.Observed.

* mixed_moments and mixed_zero_skew concern a raw auxiliary law and the
  original observation on a single probability space.
* centered_score and centered_local isolate the contribution of centering.
* Calibration.calibration gives the exact fitted probability. Calibration.flat_mass
  handles the exceptional constant arrays, including discrete row laws.
* Calibration.calibration_identity separates the two directions of disagreement
  at the fitted cutoff. Calibration.relaxed_iff and original_iff specify the
  outstanding signed estimate. Neither equivalence proves its right-hand side.
* Obstruction.no_linear examines an abstract fitted CDF. It rules out a
  proof from moment control alone and says nothing adverse about the validity
  of the wild procedure itself.
-/

/-! ## The observed row and a raw multiplier copy -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
/-- A row and a raw wild replicate with a common weight in every column. -/
def coupledRow (z:Vec p × ℝ) : Vec (p+p) :=
  Fin.append z.1 (fun j=>z.1 j*z.2)

theorem coupled_meas : Measurable (coupledRow (p:=p)) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.addCases with
  | left i => simp only [coupledRow, Fin.append_left];fun_prop
  | right i => simp only [coupledRow, Fin.append_right];fun_prop

abbrev base (P:RowLaw p) (ν:ProbabilityMeasure ℝ) :=
  (P:Measure (Vec p)).prod (ν:Measure ℝ)

def law (P:RowLaw p) (ν:ProbabilityMeasure ℝ) : RowLaw (p+p) :=
  ⟨(base P ν).map coupledRow,isProbabilityMeasure_map coupled_meas.aemeasurable⟩

theorem ipow (h:matching ν B) (k:ℕ) :
    Integrable (fun w:ℝ=>w^k) (ν:Measure ℝ) := by
  apply (integrable_const (μ:=(ν:Measure ℝ)) (B^k)).mono'
    (show Measurable (fun w:ℝ=>w^k) by fun_prop).aestronglyMeasurable
  filter_upwards [h.2.1] with w hw
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hw _

theorem fourth_min (h:matching ν B) :
    2 ≤ ∫ w:ℝ,w^4 ∂(ν:Measure ℝ) := by
  let μ:Measure ℝ:=ν
  have i:=ipow h
  have u:Integrable (fun w:ℝ=>w) μ:=by simpa using i 1
  have v:= (i 3).const_mul (2:ℝ)
  have s:= (u.const_mul (2:ℝ))
  have a:Integrable (fun w:ℝ=>w^4-2*w^3) μ:=(i 4).sub v
  have b:Integrable (fun w:ℝ=>w^4-2*w^3-w^2) μ:=a.sub (i 2)
  have c:Integrable (fun w:ℝ=>w^4-2*w^3-w^2+2*w) μ:=b.add s
  have r:0≤∫w:ℝ,w^4-2*w^3-w^2+2*w+1 ∂μ:=by
    apply integral_nonneg;intro w
    change 0≤w^4-2*w^3-w^2+2*w+1
    linarith only [sq_nonneg (w^2-1-w)]
  rw [integral_add c (integrable_const _),integral_add b s,integral_sub a (i 2),
    integral_sub (i 4) v,integral_const_mul,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at r
  unfold μ at r
  rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2] at r
  linarith only [r]

def power (a b c d w:ℝ):=(a+w*b)^2+(c+w^2*d)^2
def multiplierCap (B:ℝ):=2*(1+B^2+B^4)
theorem cap_pos (B:ℝ) : 0<multiplierCap B := by unfold multiplierCap;positivity

theorem power_range {w:ℝ} (hw:|w|≤B) (a b c d:ℝ):
    power a b c d w≤multiplierCap B*(a^2+b^2+c^2+d^2) := by
  have l:=pow_le_pow_left₀ (abs_nonneg w) hw 2
  have u:=pow_le_pow_left₀ (abs_nonneg w) hw 4
  rw [sq_abs] at l
  rw [Even.pow_abs (by decide:Even 4)] at u
  have nn:0≤a^2+b^2+c^2+d^2:=by positivity
  unfold power multiplierCap
  nlinarith only [sq_nonneg (a-w*b),sq_nonneg (c-w^2*d),
    mul_le_mul_of_nonneg_right l (sq_nonneg b),mul_le_mul_of_nonneg_right u (sq_nonneg d),
    mul_nonneg (sq_nonneg B) (show 0≤a^2+c^2+d^2 by positivity),
    mul_nonneg (show 0≤B^4 by positivity) (show 0≤a^2+b^2+c^2 by positivity),
    sq_nonneg b,sq_nonneg d]

theorem power_integral (h:matching ν B) (a b c d:ℝ) :
    Integrable (power a b c d) (ν:Measure ℝ) ∧
    (a^2+b^2+c^2+d^2)/3≤∫ w,power a b c d w ∂(ν:Measure ℝ) := by
  let μ:Measure ℝ:=ν
  have e:power a b c d=fun w=>a^2+c^2+(2*a*b)*w+(b^2+2*c*d)*w^2+d^2*w^4:=by
    funext w;unfold power;ring
  have i:Integrable (fun w:ℝ=>w) μ:=by simpa using ipow h 1
  have f:=integrable_const (μ:=μ) (a^2+c^2)
  have g:=i.const_mul (2*a*b)
  have j:=(ipow h 2).const_mul (b^2+2*c*d)
  have k:=(ipow h 4).const_mul (d^2)
  rw [e]
  refine ⟨((f.add g).add j).add k,?_⟩
  erw [integral_add ((f.add g).add j) k,integral_add (f.add g) j,
      integral_add f g,integral_const,measureReal_univ_eq_one,one_smul,
      integral_const_mul,integral_const_mul,integral_const_mul,
      h.2.2.1,h.2.2.2.1]
  linarith only [sq_nonneg a,sq_nonneg b,sq_nonneg (c+d),sq_nonneg (c+2*d),
    mul_le_mul_of_nonneg_left (fourth_min h) (sq_nonneg d)]

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
/-- Restrict the pooled coefficients to the union of the projected coordinates. -/
def pooled (I:Finset (Fin (p+p))) : Finset (Fin p) :=
  part I (Fin.castAdd p) ∪ part I (Fin.natAdd p)

theorem pooled_size (I:Finset (Fin (p+p))) : (pooled I).card ≤ I.card := by
  have q:=split_sum I (fun _=>(1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at q
  have r:I.card=(part I (Fin.castAdd p)).card+(part I (Fin.natAdd p)).card:=by exact_mod_cast q
  exact (Finset.card_union_le ..).trans r.ge

def useL (I:Finset (Fin (p+p))) (f:Vec (p+p)) (j:Fin p):ℝ:=
  if j∈part I (Fin.castAdd p) then f (Fin.castAdd p j) else 0
def useR (I:Finset (Fin (p+p))) (f:Vec (p+p)) (j:Fin p):ℝ:=
  if j∈part I (Fin.natAdd p) then f (Fin.natAdd p j) else 0

def energy (I:Finset (Fin (p+p))) (u v:Vec (p+p)) :=
  ∑ i ∈ I, (u i ^ 2 + v i ^ 2)

def total (I:Finset (Fin (p+p))) (u v:Vec (p+p)) (w:ℝ):=
  ∑ j∈pooled I, power (useL I u j) (useR I u j) (useL I v j) (useR I v j) w

theorem masks (I:Finset (Fin (p+p))) (u v:Vec (p+p)) :
    energy I u v = ∑j∈pooled I,
      ((useL I u j)^2+(useR I u j)^2+(useL I v j)^2+(useR I v j)^2) := by
  have l:(pooled I).filter (fun j=>j∈part I (Fin.castAdd p))=part I (Fin.castAdd p):=by
    ext j;simp [pooled];tauto
  have r:(pooled I).filter (fun j=>j∈part I (Fin.natAdd p))=part I (Fin.natAdd p):=by
    ext j;simp [pooled];tauto
  rw [energy,split_sum]
  simp only [useL,useR,ite_pow,zero_pow (by decide:(2:ℕ)≠0),Finset.sum_add_distrib,
    ←Finset.sum_filter,l,r]
  ring

theorem energy_bounds (h:matching ν B) (I:Finset (Fin (p+p))) (u v:Vec (p+p)) :
    Integrable (total I u v) (ν:Measure ℝ) ∧
    energy I u v/3 ≤ ∫w,total I u v w ∂(ν:Measure ℝ) ∧
    ∀ᵐ w ∂(ν:Measure ℝ), total I u v w ≤ multiplierCap B * energy I u v := by
  let f:=fun j=>power (useL I u j) (useR I u j) (useL I v j) (useR I v j)
  have fi (j):Integrable (f j) (ν:Measure ℝ):=(power_integral h ..).1
  rw [masks]
  refine ⟨integrable_finset_sum _ (fun j _=>fi j),?_,?_⟩
  · unfold total
    rw [integral_finset_sum _ (fun j _=>fi j),Finset.sum_div]
    exact Finset.sum_le_sum fun _ _=>(power_integral h ..).2
  · filter_upwards [h.2.1] with w hw
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _=>power_range hw _ _ _ _

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
def coefs (I:Finset (Fin (p+p))) (u:Vec (p+p)) (w:ℝ) : Vec p :=
  fun j=>useL I u j + w*useR I u j

theorem split_coeff (I:Finset (Fin (p+p))) (u:Vec (p+p)) (w:ℝ) (x:Vec p):
    (∑j∈pooled I,coefs I u w j*x j) =
      (∑j∈part I (Fin.castAdd p),u (Fin.castAdd p j)*x j)+
      ∑j∈part I (Fin.natAdd p),w*u (Fin.natAdd p j)*x j := by
  have l:(pooled I).filter (fun j=>j∈part I (Fin.castAdd p))=part I (Fin.castAdd p):=by
    ext j;simp [pooled];tauto
  have r:(pooled I).filter (fun j=>j∈part I (Fin.natAdd p))=part I (Fin.natAdd p):=by
    ext j;simp [pooled];tauto
  simp only [coefs,useL,useR,add_mul,mul_ite,ite_mul,zero_mul,mul_zero,
    Finset.sum_add_distrib,←Finset.sum_filter,l,r]

theorem row_phase (I:Finset (Fin (p+p))) (u v:Vec (p+p)) (w:ℝ) (x:Vec p) :
    lin I u (coupledRow (x,w)) + quad I v (coupledRow (x,w)) =
      lin (pooled I) (coefs I u w) x + quad (pooled I) (coefs I v (w^2)) x := by
  unfold lin quad
  rw [split_sum I,split_sum I,split_coeff,split_coeff I v _ (fun j=>x j^2)]
  simp only [coupledRow,Fin.append_left,Fin.append_right,mul_pow]
  congr 2 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem row_transform (I:Finset (Fin (p+p))) (u v:Vec (p+p)) (P:RowLaw p) (ν:ProbabilityMeasure ℝ) :
    transform (law P ν) I u v=
      ‖∫w, (∫x, wave (lin (pooled I) (coefs I u w) x + quad (pooled I) (coefs I v (w^2)) x)
        ∂(P:Measure (Vec p))) ∂(ν:Measure ℝ)‖ := by
  let f:=fun y=>lin I u y+quad I v y
  have mf:Measurable f:=by unfold f lin quad;fun_prop
  have i:=wave_int (μ:=base P ν) (mf.comp coupled_meas)
  change ‖∫ y,wave (f y) ∂(base P ν).map coupledRow‖=_
  rw [integral_map coupled_meas.aemeasurable
    ((show Measurable (fun y=>wave (f y)) by unfold wave;fun_prop).aestronglyMeasurable)]
  unfold base at *
  simp only [Function.comp_apply] at i
  rw [integral_prod_symm _ i]
  simp only [Function.comp_apply,f,row_phase]

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
def newGap (B ρ:ℝ) := 1-(1-ρ)/(6*multiplierCap B)

theorem new_bounds (B:ℝ) (r0:0≤ρ) (r1:ρ<1) : 0≤newGap B ρ ∧ newGap B ρ<1:=by
  have c:=cap_pos B
  unfold newGap
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_),
    sub_lt_self _ (div_pos (sub_pos.mpr r1) (by positivity))⟩
  unfold multiplierCap
  linarith [sq_nonneg B,show 0≤B^4 by positivity]

theorem energy_test {T:ℝ→ℝ} {A:ℝ} {f:ℝ→ℂ}
    (r1:ρ<1) (ap:0<A) (big:(3*b)^2≤A)
    (ti:Integrable T (ν:Measure ℝ))
    (lo:A/3≤∫ w,T w ∂(ν:Measure ℝ))
    (hi:∀ᵐ w ∂(ν:Measure ℝ),T w≤multiplierCap B*A)
    (norm:∀w, ‖f w‖≤1) (test:∀w,b^2≤T w→‖f w‖≤ρ) :
    ‖∫ w,f w ∂(ν:Measure ℝ)‖≤newGap B ρ := by
  let μ:Measure ℝ:=ν
  let c:=(1-ρ)/(multiplierCap B*A)
  have cp:0<c:=div_pos (sub_pos.mpr r1) (mul_pos (cap_pos B) ap)
  have eq:c*(multiplierCap B*A)=1-ρ:=div_mul_cancel₀ _ (mul_pos (cap_pos B) ap).ne'
  have ie:Integrable (fun w=>1+c*(b^2-T w)) μ:=
    (integrable_const _).add (((integrable_const _).sub ti).const_mul _)
  have le:∀ᵐw ∂μ,‖f w‖≤1+c*(b^2-T w):=by
    filter_upwards [hi] with w hw
    by_cases bo:b^2≤T w
    · linarith only [test w bo,eq,mul_le_mul_of_nonneg_left hw cp.le,mul_nonneg cp.le (sq_nonneg b)]
    exact (norm w).trans (le_add_of_nonneg_right (mul_nonneg cp.le (sub_nonneg.mpr (le_of_not_ge bo))))
  apply (norm_integral_le_of_norm_le ie le).trans
  have ii:Integrable (fun w=>c*(b^2-T w)) μ:=((integrable_const _).sub ti).const_mul _
  rw [integral_add (integrable_const _) ii,integral_const_mul,
    integral_sub (integrable_const _) ti,integral_const,integral_const,measureReal_univ_eq_one,
    one_smul,one_smul]
  have k:(1-ρ)/(6*multiplierCap B)=c*A/6:=by
    have :=cap_pos B
    unfold c;field_simp
    ring
  rw [newGap,k]
  linarith only [mul_le_mul_of_nonneg_left lo cp.le,mul_le_mul_of_nonneg_left big cp.le,mul_pos cp ap]

/-- The original and its raw multiplier copy can use the same projected
coordinates. The projection order in the hypothesis does not double. -/
theorem joint_gap (h:matching ν B) (bp:0<b) (r1:ρ<1) (g:projectedGap P m b ρ) :
    projectedGap (law P ν) m (3*b) (newGap B ρ) := by
  intro I _ card u v big
  rw [phase_norm,row_transform]
  have z:=energy_bounds h I u v
  apply energy_test r1 (lt_of_lt_of_le (by positivity : 0<(3*b)^2) big) big z.1 z.2.1 z.2.2
  · intro w;exact wave_bound _ _
  intro w high
  have ne:(pooled I).Nonempty:=by
    by_contra ho
    rw [total,Finset.not_nonempty_iff_eq_empty.mp ho,Finset.sum_empty] at high
    exact (not_le_of_gt (sq_pos_of_pos bp)) high
  have yes:=g (pooled I) ne ((pooled_size I).trans card) (coefs I u w) (coefs I v (w^2)) high
  rw [phase_norm] at yes
  exact yes

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
theorem joint_blocks (P:RowLaw p) (h:matching ν B) (i j:Fin p) :
    correl (law P ν) (Fin.castAdd p i) (Fin.castAdd p j)=correl P i j ∧
    correl (law P ν) (Fin.natAdd p i) (Fin.natAdd p j)=correl P i j ∧
    correl (law P ν) (Fin.castAdd p i) (Fin.natAdd p j)=0 ∧
    correl (law P ν) (Fin.natAdd p i) (Fin.castAdd p j)=0 := by
  have map (u v:Fin (p+p)) : correl (law P ν) u v =
      ∫z,coupledRow z u*coupledRow z v ∂base P ν := by
    change (∫y,y u*y v ∂(base P ν).map coupledRow)=_
    exact integral_map coupled_meas.aemeasurable
      (show Measurable (fun y:Vec (p+p)=>y u*y v) by fun_prop).aestronglyMeasurable
  have prod (f:ℝ→ℝ): (∫z,(z.1 i*z.1 j)*f z.2 ∂base P ν)=
      correl P i j*(∫w,f w ∂(ν:Measure ℝ)) :=
    integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=(ν:Measure ℝ))
      (fun x=>x i*x j) f
  simp only [map,coupledRow,Fin.append_left,Fin.append_right]
  refine ⟨?_,?_,?_,?_⟩
  · simpa using prod (fun _=>1)
  · rw [show (fun z:Vec p × ℝ=>z.1 i*z.2*(z.1 j*z.2)) =
         (fun z=>z.1 i*z.1 j*z.2^2) by funext;ring,prod (fun w=>w^2),h.2.2.2.1,mul_one]
  · simpa only [h.2.2.1,mul_zero,mul_assoc] using prod (fun w=>w)
  · rw [show (fun z:Vec p × ℝ=>z.1 i*z.2*z.1 j) =
         (fun z=>z.1 i*z.1 j*z.2) by funext;ring,prod (fun w=>w),h.2.2.1,mul_zero]

theorem joint_standard (std:standardRows P) (h:matching ν B) : standardRows (law P ν) := by
  intro i
  constructor
  · change (∫y,y i ∂(base P ν).map coupledRow)=0
    rw [integral_map coupled_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    induction i using Fin.addCases with
    | left k =>
      simp only [coupledRow,Fin.append_left,base]
      rw [integral_fun_fst (fun x:Vec p=>x k),(std k).1,smul_zero]
    | right k =>
      simp only [coupledRow,Fin.append_right,base]
      rw [integral_prod_mul (fun x:Vec p=>x k) (fun w:ℝ=>w),(std k).1,zero_mul]
  · induction i using Fin.addCases with
    | left k =>exact (joint_blocks P h k k).1.trans (std k).2
    | right k =>exact (joint_blocks P h k k).2.1.trans (std k).2

theorem joint_fourth (mom:momentBound P 4 M) (h:matching ν B) (mp:0≤M) :
    momentBound (law P ν) 4 (M*(1+B^4)) := by
  have e(x:ℝ): |x|^(4:ℝ)=x^4:=by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide:Even 4)]
  have wi:=ipow h 4
  have wb:(∫w:ℝ,w^4 ∂(ν:Measure ℝ))≤B^4:=by
    apply (integral_mono_ae wi (integrable_const (B^4)) ?_).trans_eq
    · simp
    filter_upwards [h.2.1] with w hw
    simpa only [Even.pow_abs (by decide:Even 4)] using pow_le_pow_left₀ (abs_nonneg _) hw 4
  have input (i:Fin p): Integrable (fun x:Vec p=>x i^4) (P:Measure _) ∧
      (∫x:Vec p,x i^4 ∂(P:Measure _))≤M:=by simpa only [e] using mom i
  intro i
  simp only [e]
  have mh:Measurable (fun y:Vec (p+p)=>y i^4):=by fun_prop
  change Integrable _ ((base P ν).map coupledRow) ∧ (∫y,_ ∂(base P ν).map coupledRow)≤_
  rw [integrable_map_measure mh.aestronglyMeasurable coupled_meas.aemeasurable,
    integral_map coupled_meas.aemeasurable mh.aestronglyMeasurable]
  induction i using Fin.addCases with
  | left k =>
    simp only [Function.comp_def,coupledRow,Fin.append_left,base]
    refine ⟨?_,?_⟩
    · simpa using (input k).1.mul_prod (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ))
    rw [integral_fun_fst (fun x:Vec p=>x k^4),measureReal_univ_eq_one,one_smul]
    exact (input k).2.trans (le_mul_of_one_le_right mp (by linarith [show 0≤B^4 by positivity]))
  | right k =>
    simp only [Function.comp_def,coupledRow,Fin.append_right,base,mul_pow]
    refine ⟨(input k).1.mul_prod wi,?_⟩
    rw [integral_prod_mul (fun x:Vec p=>x k^4) (fun w:ℝ=>w^4)]
    exact mul_le_mul (input k).2 (wb.trans (by linarith)) (by linarith [fourth_min h]) mp

theorem joint_spectrum (spec : spectralBounds P κ K) (hm : matching ν B) :
    spectralBounds (law P ν) κ K := by
  intro z
  have ll (i j : Fin p) := (joint_blocks P hm i j).1
  have rr (i j : Fin p) := (joint_blocks P hm i j).2.1
  have lr (i j : Fin p) := (joint_blocks P hm i j).2.2.1
  have rl (i j : Fin p) := (joint_blocks P hm i j).2.2.2
  have h := spec (fun i => z (Fin.castAdd p i))
  have g := spec (fun i => z (Fin.natAdd p i))
  simp only [Fin.sum_univ_add,ll,rr,lr,rl,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,
    mul_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem joint_factor {A : Matrix (Fin p) (Fin p) ℝ} (hm : matching ν B)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j) (i j : Fin (p+p)) :
    (∑ l, twin A i l * twin A j l) = correl (law P ν) i j := by
  have ll (i j : Fin p) := (joint_blocks P hm i j).1
  have rr (i j : Fin p) := (joint_blocks P hm i j).2.1
  have lr (i j : Fin p) := (joint_blocks P hm i j).2.2.1
  have rl (i j : Fin p) := (joint_blocks P hm i j).2.2.2
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.sum_univ_add,twin,Fin.append_left,Fin.append_right,Pi.zero_apply,mul_zero,
      zero_mul,Finset.sum_const_zero,add_zero,zero_add,fac,ll,rr,lr,rl]


end SelfNormalized.WildCube.Observed
end
end

/-! ## Common-sample identities and signed moments -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
def bindRows (z:Rows n p × Vec n) : Rows n (p+p) :=
  fun i=>coupledRow (z.1 i,z.2 i)

theorem bind_law (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ) :
    MeasurePreserving bindRows ((sample P n).prod (Gaussian.weights ν n)) (sample (law P ν) n) := by
  have a := measurePreserving_arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
    (fun _=>(P:Measure (Vec p))) (fun _=>(ν:Measure ℝ))
  have g:MeasurePreserving (fun z:Fin n→Vec p × ℝ=>fun i=>coupledRow (z i))
      (Measure.pi (fun _ :Fin n=>base P ν)) (sample (law P ν) n) := by
    apply measurePreserving_pi
    intro i
    exact ⟨coupled_meas,rfl⟩
  exact g.comp (a.symm (MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n)))

def observed (x:Rows n p):Vec p:=fun j=>component x j

def flag (S:Set (Vec p)) (x:Rows n p) : ℝ := S.indicator (fun _=>1) (observed x)

theorem observed_m:Measurable (observed (n:=n) (p:=p)) :=
  measurable_pi_lambda _ (fun j=>component_measurable j)

theorem flag_int (P:RowLaw p) (n:ℕ) {S:Set (Vec p)} (ms:MeasurableSet S) :
    Integrable (flag S) (sample P n) ∧ (∫x,flag S x ∂sample P n)=rectangleMass P n S := by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have f:flag S (n:=n)=(observed ⁻¹' S).indicator (fun _=>1):=by rfl
  rw [f]
  refine ⟨(integrable_const _).indicator (ms.preimage observed_m),?_⟩
  rw [integral_indicator (ms.preimage observed_m),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem flag_factor (z:Rows n p × Vec n) (S T:Set (Vec p)):
    flag (tensor S T) (bindRows z)=flag S z.1*T.indicator (fun _=>1) (rawRoot z.1 z.2):=by
  have e: observed (bindRows z)=stack (observed z.1,rawRoot z.1 z.2):=by
    funext i
    induction i using Fin.addCases <;>
      simp only [observed,stack,rawRoot,component,columnNorm,bindRows,coupledRow,
        Fin.append_left,Fin.append_right,weighted,mul_comm]
  unfold flag
  rw [e]
  simp only [Set.indicator,stack_tensor]
  split_ifs <;>simp_all [stack_tensor]

def firstTest (T:Set (Vec p)) : Set (Vec (p+p)) := tensor T Set.univ

theorem raw_left (ν:ProbabilityMeasure ℝ) (z:Rows n p × Vec n) (T:Set (Vec p)):
    rawProb ν (firstTest T) (bindRows z)=rawProb ν T z.1:=by
  have id (w:Vec n): (fun j=>rawRoot (bindRows z) w (Fin.castAdd p j))=rawRoot z.1 w:=by
    funext j
    simp only [rawRoot,component,columnNorm,bindRows,coupledRow,Fin.append_left,weighted]
  unfold rawProb
  simp only [firstTest,tensor,Set.mem_setOf_eq,Set.mem_univ,and_true,id]

theorem raw_m (ν:ProbabilityMeasure ℝ) {T:Set (Vec p)} (mt:MeasurableSet T) :
    Measurable (rawProb ν (n:=n) T) := by
  have f:Measurable (fun z:Rows n p × Vec n=>rawRoot z.1 z.2):=by
    apply measurable_pi_lambda
    intro j
    have w:Measurable (fun z:Rows n p × Vec n=>weighted z.1 z.2):=by unfold weighted;fun_prop
    exact (component_measurable j).comp w
  exact (measurable_measure_prodMk_left (ν:=Gaussian.weights ν n) (mt.preimage f)).ennreal_toReal

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
def mixed (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n k:ℕ) (S T:Set (Vec p)) :=
  ∫x,flag S x*(rawProb ν T x)^k ∂sample P n

theorem block_m {S T:Set (Vec p)} (ms:MeasurableSet S) (mt:MeasurableSet T):
    MeasurableSet (tensor S T) := by
  exact (ms.preimage (show Measurable (fun z:Vec (p+p)=>fun i=>z (Fin.castAdd p i)) by fun_prop)).inter
    (mt.preimage (show Measurable (fun z:Vec (p+p)=>fun i=>z (Fin.natAdd p i)) by fun_prop))

theorem mixed_int (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n k:ℕ)
    {S T:Set (Vec p)} (ms:MeasurableSet S) (mt:MeasurableSet T) :
    Integrable (fun x=>flag S x*(rawProb ν T x)^k) (sample P n) := by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure (Gaussian.weights ν n):=Measure.pi.instIsProbabilityMeasure _
  have fm:Measurable (flag (n:=n) S):=(measurable_const.indicator ms).comp observed_m
  apply (integrable_const (1:ℝ)).mono' (fm.mul ((raw_m ν mt).pow_const k)).aestronglyMeasurable
  filter_upwards with x
  have q:rawProb ν T x∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
  have v:flag S x∈Icc (0:ℝ) 1:=by unfold flag;by_cases b:observed x∈S <;>simp [b]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg v.1 (pow_nonneg q.1 _))]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ q.1 q.2) v.1).trans (by simpa using v.2)

theorem mixed_zero (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n:ℕ)
    {S:Set (Vec p)} (ms:MeasurableSet S) (T:Set (Vec p)) :
    mixed ν P n 0 S T=rectangleMass P n S:=by
  simpa only [mixed,pow_zero,mul_one] using (flag_int P n ms).2

/-- All levels of this recursion use fresh multipliers on the original rows.
Neither the observations nor the conditioning law are resampled. -/
theorem mixed_step (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n k:ℕ)
    {S T:Set (Vec p)} (ms:MeasurableSet S) (mt:MeasurableSet T) :
    mixed ν P n (k+1) S T=mixed ν (law P ν) n k (tensor S T) (firstTest T) := by
  let μ:=sample P n
  let W:=Gaussian.weights ν n
  let z:=bind_law P ν n
  have i:=mixed_int ν (law P ν) n k (block_m ms mt) (block_m mt MeasurableSet.univ)
  let f:=fun y:Rows n (p+p)=>flag (tensor S T) y*(rawProb ν (firstTest T) y)^k
  have pull: (∫y,f y ∂sample (law P ν) n)=∫x,f (bindRows x) ∂μ.prod W:=by
    rw [←z.map_eq,integral_map z.measurable.aemeasurable (by rw [z.map_eq];exact i.aestronglyMeasurable)]
  have gi:Integrable (fun x=>f (bindRows x)) (μ.prod W):=(z.integrable_comp i.aestronglyMeasurable).mpr i
  change _ = ∫y,f y ∂sample (law P ν) n
  rw [pull,integral_prod _ gi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,flag_factor,raw_left]
  have test:(∫ w,T.indicator (fun _=>1) (rawRoot x w) ∂W)=rawProb ν T x:=by
    have rm:Measurable (rawRoot x):=by
      apply measurable_pi_lambda
      intro j
      exact (component_measurable j).comp (show Measurable (weighted x) by unfold weighted;fun_prop)
    change (∫w,(rawRoot x ⁻¹' T).indicator (fun _=> (1:ℝ)) w ∂W)=_
    rw [integral_indicator (mt.preimage rm),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [integral_mul_const,integral_const_mul,test,pow_succ]
  ring

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
/-- The population input for an arbitrary symmetric hyper-rectangle. -/
def Population : Prop :=
  ∀ M κ K b ρ:ℝ, 0≤M → 0<κ → 0<K → 0<b → 0≤ρ → ρ<1 →
    ∃ C S:ℝ, 0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑l,A i l*A j l)=correl P i j) →
      ∀ E,Test E → |rectangleMass P n E-G A E|≤C*relaxed n p

/-- The observation and all multiplier draws in mixed share the original data. -/
def MomentRate (ν:ProbabilityMeasure ℝ) (k:ℕ) (M κ K b ρ:ℝ) : Prop :=
  ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
    (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) →
    ∀ S T, Test S → Test T →
    |mixed ν P n k S T - G A S*(G A T)^k| ≤ C*relaxed n p

theorem joint_data {L:ℝ} (h:matching ν B) (mp:0≤M) (bp:0<b) (r1:ρ<1)
    (data:Data L M κ K b ρ n P) :
    Data L (M*(1+B^4)) κ K (3*b) (newGap B ρ) n (law P ν) :=
  ⟨joint_standard data.std h,joint_fourth data.fourth h mp,
    joint_spectrum data.spectrum h,joint_gap h bp r1 data.gap⟩

theorem moment_induction (pop:Population) (h:matching ν B)
    (kp:0<κ) (Kp:0<K) (k:ℕ) :
    ∀ (M b ρ:ℝ),0≤M → 0<b → 0≤ρ → ρ<1 → MomentRate ν k M κ K b ρ := by
  induction k with
  | zero =>
    intro M b ρ mp bp r0 r1
    obtain ⟨C,L,cp,lp,H⟩:=pop M κ K b ρ mp kp Kp bp r0 r1
    refine ⟨C,L,cp,lp,?_⟩
    intro n p _ _ P A data fac S T s _
    rw [mixed_zero ν P n (RowCoefficient.rectangleMeas s.rect),pow_zero,mul_one]
    exact H n p P A data fac S s
  | succ k ih =>
    intro M b ρ mp bp r0 r1
    have gap:=new_bounds B r0 r1
    obtain ⟨C,L,cp,lp,H⟩:=ih (M*(1+B^4)) (3*b) (newGap B ρ)
      (by positivity) (by positivity) gap.1 gap.2
    refine ⟨C*8,L,by positivity,lp,?_⟩
    intro n p _ _ P A data fac S T s t
    letI:NeZero (p+p):=⟨by have :=NeZero.pos p;omega⟩
    have q:=H n (p+p) (law P ν) (twin A) (joint_data h mp bp r1 data)
      (joint_factor h fac) (tensor S T) (firstTest T)
      (tensor_test s t) (tensor_test t (all_test p))
    have one:G A Set.univ=1:=measureReal_univ_eq_one
    rw [firstTest,G_tensor A s t,G_tensor A t (all_test p),one,mul_one] at q
    rw [mixed_step ν P n k (RowCoefficient.rectangleMeas s.rect) (RowCoefficient.rectangleMeas t.rect),
      pow_succ',←mul_assoc]
    exact q.trans ((mul_le_mul_of_nonneg_left twice_dim cp.le).trans_eq (mul_assoc _ _ _).symm)

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
/-- A signed error localized by the original statistic, without taking
an absolute value inside the sampling expectation. -/
def localError (P:RowLaw p) (S:Set (Vec p)) (a:ℝ) (f:Rows n p→ℝ) :=
  ∫ x, flag S x*(f x-a) ∂sample P n

theorem local_identity (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n:ℕ) (a:ℝ)
    {S T:Set (Vec p)} (ms:MeasurableSet S) (mt:MeasurableSet T) :
    localError P S a (rawProb ν (n:=n) T)=mixed ν P n 1 S T-rectangleMass P n S*a:=by
  have i:Integrable (fun x=>flag S x *rawProb ν T x) (sample P n):=by
    simpa only [pow_one] using mixed_int ν P n 1 ms mt
  have j:=flag_int P n ms
  simp only [localError,mul_sub,mixed,pow_one]
  rw [integral_sub i (j.1.mul_const a),integral_mul_const,j.2]

theorem local_of_moments (pop:Population) (h:Parameters ν B η β M κ K b ρ) :
    ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
      (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀ S T, Test S → Test T →
      |localError P S (G A T) (rawProb ν (n:=n) T)| ≤ C*relaxed n p := by
  have kp:=h.lower.trans_le h.ordered
  obtain ⟨C,L,cp,lp,prod⟩:=moment_induction pop h.weights h.lower kp 1 M b ρ
    h.moment h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨D,J,dp,_,obs⟩:=pop M κ K b ρ h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C+D,max L J,by positivity,lp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A data fac S T s t
  have q:=prod n p P A (data.restrict (le_max_left ..)) fac S T s t
  rw [pow_one] at q
  have w:=obs n p P A (data.restrict (le_max_right ..)) fac S s
  rw [local_identity _ _ _ _ (RowCoefficient.rectangleMeas s.rect) (RowCoefficient.rectangleMeas t.rect),add_mul]
  apply (abs_sub_le _ (G A S*G A T) _).trans
  apply add_le_add q
  rw [←sub_mul,abs_mul,abs_sub_comm (G A S),abs_of_nonneg (by exact measureReal_nonneg:0≤G A T)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by exact measureReal_le_one:G A T≤1)).trans w

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem population_input : Population :=
  fun _ _ _ _ _ m k K b r u => Replica.symmetric_rate m k K b r u

/-- For each fixed k, uniform in n,p and the two symmetric boxes.
The k multiplier vectors all act on the very same sample. -/
theorem mixed_moments (h:Parameters ν B η β M κ K b ρ) (k:ℕ) :
    MomentRate ν k M κ K b ρ :=
  moment_induction population_input h.weights h.lower (h.lower.trans_le h.ordered)
    k M b ρ h.moment h.freq_pos h.gap_lo h.gap_hi

/-- Signed discrepancy, on the event that the original root lies in S. -/
theorem signed_local (h:Parameters ν B η β M κ K b ρ) :
    ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
      (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀ S T, Test S → Test T →
      |localError P S (G A T) (rawProb ν (n:=n) T)| ≤ C*relaxed n p :=
  local_of_moments population_input h

end SelfNormalized.WildCube.Observed
end
end

/-! ## Smooth tests for the centered conditional CDF -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
open EmpiricalCube

/-- The finite difference caused by replacing each raw row with its centered version. -/
def centerDrift (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ) [NeZero p] (S:Set (Vec p)) (t:ℝ) :=
  ∫ x, flag S x*(wildCDF ν t x-rawCDF ν t x) ∂sample P n

def scoreError (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (n:ℕ) [NeZero p] (S:Set (Vec p))
    (t a:ℝ) (g:ℝ→ℝ) :=
  ∫x,flag S x*(g (wildCDF ν t x)-g a) ∂sample P n

def quadraticTest (g:ℝ→ℝ) (a d:ℝ) : Prop :=
  Measurable g ∧ |d|≤1 ∧ ∀u∈Icc (0:ℝ) 1, |g u-g a-d*(u-a)|≤(u-a)^2

theorem score_bound [NeZero p] (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n:ℕ)
    {S:Set (Vec p)} (ms:MeasurableSet S) (t a d:ℝ) (g:ℝ→ℝ) (q:quadraticTest g a d) :
    |scoreError P ν n S t a g - d*centerDrift P ν n S t| ≤
      (∫ x,errSq ν t a x ∂sample P n)+|localError P S a (rawCDF (n:=n) ν t)| := by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f:=wildCDF (n:=n) (p:=p) ν t
  let r:=rawCDF (n:=n) (p:=p) ν t
  let Y:=fun x=>flag S x*(g (f x)-g a-d*(f x-a))
  let W:=fun x=>flag S x*(r x-a)
  let Z:=fun x=>flag S x*(f x-r x)
  have fm:Measurable (flag (n:=n) S):=(measurable_const.indicator ms).comp observed_m
  have mf:Measurable f:=wildCDF_measurable ν t
  have ym:Measurable Y:=fm.mul (((q.1.comp mf).sub_const _).sub ((mf.sub_const _).const_mul _))
  have bound:∀ᵐ x ∂μ,‖Y x‖≤errSq ν t a x:=by
    filter_upwards with x
    have v:flag S x∈Icc (0:ℝ) 1:=by unfold flag;by_cases b:observed x∈S <;>simp [b]
    unfold Y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg v.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) v.2).trans (q.2.2 _ (wildCDF_mem ν t x))
  have ei:=errSq_integrable μ ν t a
  have yi:Integrable Y μ:=ei.mono' ym.aestronglyMeasurable bound
  have ii:Integrable (fun x=>flag S x*r x) μ:=by
    simpa only [pow_one] using mixed_int ν P n 1 ms (RowCoefficient.rectangleMeas (cube_rectangle t))
  have wi:Integrable W μ:=by
    simp only [W,mul_sub]
    exact ii.sub ((flag_int P n ms).1.mul_const a)
  have fi:Integrable (fun x=>flag S x*f x) μ:=by
    apply (integrable_const (1:ℝ)).mono' (fm.mul mf).aestronglyMeasurable
    filter_upwards with x
    have v:flag S x∈Icc (0:ℝ) 1:=by unfold flag;by_cases b:observed x∈S <;>simp [b]
    have m:f x∈Icc (0:ℝ) 1:=wildCDF_mem ν t x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg v.1 m.1)]
    exact (mul_le_of_le_one_left m.1 v.2).trans m.2
  have zi:Integrable Z μ:=by simp only [Z,mul_sub];exact fi.sub ii
  have eq: (fun x=>flag S x*(g (f x)-g a)) = fun x=>Y x + d*W x + d*Z x:=by
    funext x;unfold Y W Z;ring
  change |(∫x,flag S x*(g (f x)-g a) ∂μ)-d*(∫x,Z x ∂μ)| ≤ _ + |∫x,W x ∂μ|
  have hi:Integrable (fun x=>Y x+d*W x) μ:=yi.add (wi.const_mul d)
  rw [eq,integral_add hi (zi.const_mul d),integral_add yi (wi.const_mul d),
    integral_const_mul,integral_const_mul,add_sub_cancel_right]
  apply (abs_add_le ..).trans
  rw [abs_mul,←Real.norm_eq_abs]
  exact add_le_add (norm_integral_le_of_norm_le ei bound)
    (mul_le_of_le_one_left (abs_nonneg _) q.2.1)

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
open EmpiricalCube

/-- Same-sample expansion for a smooth function of the actual centered fitted
CDF at a deterministic central radius. The linear change under centering
is explicit. The bound is simultaneous over the indicated tests and radii. -/
theorem centered_score (h:Parameters ν B η β M κ K b ρ) :
    ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
      (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀ S, Test S → ∀ t, curve A t∈Icc (η/2) (1-η/2) →
      ∀ (g:ℝ→ℝ) d, quadraticTest g (curve A t) d →
      |scoreError P ν n S t (curve A t) g-d*centerDrift P ν n S t| ≤ C*relaxed n p := by
  obtain ⟨C,L,cp,lp,err⟩:=Replica.actual_mse h
  obtain ⟨D,J,dp,_,loc⟩:=signed_local h
  refine ⟨C+D,max L J,by positivity,lp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A data fac S s t c g d q
  have v:=err n p P A (data.restrict (le_max_left ..)) fac t c
  have w:=loc n p P A (data.restrict (le_max_right ..)) fac S (cube t) s (cube_test p t)
  rw [G_eq A (cube_test p t)] at w
  rw [add_mul]
  exact (score_bound ν P n (RowCoefficient.rectangleMeas s.rect) t _ _ _ q).trans (add_le_add v w)

/-- Identity score. No centrality condition is needed for this case. -/
theorem centered_local (h:Parameters ν B η β M κ K b ρ) :
    ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
      (∀i j,(∑l,A i l*A j l)=correl P i j) →
      ∀ S, Test S → ∀ t,
      |localError P S (curve A t) (wildCDF (n:=n) ν t)-centerDrift P ν n S t| ≤ C*relaxed n p := by
  obtain ⟨C,L,cp,lp,loc⟩:=signed_local h
  refine ⟨C,L,cp,lp,?_⟩
  intro n p _ _ P A data fac S s t
  have w:=loc n p P A data fac S (cube t) s (cube_test p t)
  rw [G_eq A (cube_test p t)] at w
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have ms:=RowCoefficient.rectangleMeas s.rect
  have fm:Measurable (flag (n:=n) S):=(measurable_const.indicator ms).comp observed_m
  have fi:Integrable (fun x:Rows n p=>flag S x*wildCDF ν t x) μ:=by
    apply (integrable_const (1:ℝ)).mono' (fm.mul (wildCDF_measurable ν t)).aestronglyMeasurable
    filter_upwards with x
    have v:flag S x∈Icc (0:ℝ) 1:=by unfold flag;by_cases b:observed x∈S <;>simp [b]
    have m:=wildCDF_mem ν t x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg v.1 m.1)]
    exact (mul_le_of_le_one_left m.1 v.2).trans m.2
  have ii:Integrable (fun x=>flag S x*rawCDF ν t x) μ:=by
    simpa only [pow_one] using mixed_int ν P n 1 ms (RowCoefficient.rectangleMeas (cube_rectangle t))
  have k:Integrable (fun x=>flag S x*curve A t) μ:=(flag_int P n ms).1.mul_const _
  change |(∫x,flag S x*(wildCDF ν t x-curve A t) ∂μ)-(∫x,flag S x*(wildCDF ν t x-rawCDF ν t x) ∂μ)|≤_
  simp only [mul_sub,integral_sub fi k,integral_sub fi ii,sub_sub_sub_cancel_left]
  rw [←integral_sub ii k]
  simp only [←mul_sub]
  exact w

end SelfNormalized.WildCube.Observed
end
end

/-! ## Conditional continuity and exact calibration -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration

theorem avoids (h:(ν:Measure ℝ) ≪ volume) (c:ℝ) : ∀ᵐ z ∂(ν:Measure ℝ), z≠c := by
  exact h.ae_le (show ∀ᵐ z:ℝ ∂volume, z≠c by simp [ae_iff])

theorem split_ae (ν:ProbabilityMeasure ℝ) (i:Fin (n+1)) (q:Vec (n+1)→Prop)
    (mq:MeasurableSet {w|q w})
    (cond:∀ᵐ w ∂Gaussian.weights ν n,∀ᵐ u ∂(ν:Measure ℝ),
      q (i.insertNth (α:=fun _=>ℝ) u w)) :
    ∀ᵐ w ∂Gaussian.weights ν (n+1), q w := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  have a:MeasurePreserving e (Gaussian.weights ν (n+1))
      ((ν:Measure ℝ).prod (Gaussian.weights ν n)) :=
    measurePreserving_piFinSuccAbove (α:=fun _=>ℝ) (fun _=>(ν:Measure ℝ)) i
  have f:= (MeasurePreserving.symm e a).comp Measure.measurePreserving_swap
  rw [←f.map_eq,ae_map_iff f.measurable.aemeasurable mq]
  apply (Measure.ae_prod_iff_ae_ae (mq.preimage f.measurable)).mpr
  exact cond

theorem nz (ν:ProbabilityMeasure ℝ) (h:(ν:Measure ℝ) ≪ volume) (i:Fin n) :
    ∀ᵐ w ∂Gaussian.weights ν n, w i≠0:=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    apply split_ae ν i _ (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
    filter_upwards with w
    simpa only [Fin.insertNth_apply_same] using avoids h 0

/-- After freezing the other weights, a level set lies among at most two roots.
When t² = 1 the quadratic term disappears but the equation is still nontrivial. -/
theorem roots (h:(ν:Measure ℝ) ≪ volume) {c r:ℝ} (cn:c≠0) (rp:0<r) (s t:ℝ):
    ∀ᵐ u ∂(ν:Measure ℝ), (u*c+s)^2 ≠ t^2*((u*c)^2+r) := by
  by_cases z:∃u:ℝ,(u*c+s)^2=t^2*((u*c)^2+r)
  · obtain ⟨z,hz⟩:=z
    filter_upwards [avoids h z,avoids h ((-2*s-(1-t^2)*z*c)/((1-t^2)*c))] with u uz uo
    intro hu
    have e: (u-z)*c*((1-t^2)*c*u+(1-t^2)*z*c+2*s)=0:=by
      linear_combination hu - hz
    have d:=(mul_eq_zero.mp e).resolve_left (mul_ne_zero (sub_ne_zero.mpr uz) cn)
    by_cases w:1-t^2=0
    · rw [w] at d
      have a:s=0:=by linarith
      rw [a,show t^2=1 by linarith] at hu
      linarith
    apply uo
    rw [eq_div_iff (mul_ne_zero w cn)]
    linarith
  exact ae_of_all _ (fun u e=>z ⟨u,e⟩)
end Calibration
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration

theorem residual_sum [NeZero n] (x:Rows n p) (j:Fin p) :
    (∑i,centered x i j)=0:=by
  have np:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  simp only [centered,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ np,sub_self]

theorem column_atom (h:(ν:Measure ℝ) ≪ volume) (x:Rows n p) (j:Fin p)
    (i:Fin n) (c: centered x i j≠0) (t:ℝ):
    ∀ᵐ w ∂Gaussian.weights ν n, |component (weighted (centered x) w) j|≠t := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    have m:Measurable (fun w:Vec (n+1)=>|component (weighted (centered x) w) j|):=
      ((component_measurable j).comp (show Measurable (weighted (centered x)) by
        unfold weighted;fun_prop)).abs
    have non:∃k:Fin n,centered x (i.succAbove k) j≠0:=by
      by_contra! all
      have q:=residual_sum x j
      rw [i.sum_univ_succAbove] at q
      simp [all,c] at q
    obtain ⟨k,ck⟩:=non
    apply split_ae ν i _ (measurableSet_eq_fun m measurable_const).compl
    filter_upwards [nz ν h k] with w wk
    let y:=fun l:Fin n=>w l*centered x (i.succAbove l) j
    let r:=∑l,(y l)^2
    let s:=∑l,y l
    have rp:0<r:=Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨k,Finset.mem_univ _,sq_pos_of_ne_zero
      (mul_ne_zero wk ck)⟩
    filter_upwards [roots h c rp s t] with u root
    simp only [component,columnNorm,weighted,i.sum_univ_succAbove,
      Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    change |(u*centered x i j+s)/√((u*centered x i j)^2+r)| ≠ t
    intro eq
    apply root
    have a:=congrArg (fun z:ℝ=>z^2) eq
    have pp:0<(u*centered x i j)^2+r:=by positivity
    simp only [sq_abs,div_pow,Real.sq_sqrt pp.le] at a
    exact (div_eq_iff pp.ne').mp a

def Active (x:Rows n p):Prop:=∃j i, centered x i j ≠ 0

theorem max_atom [NeZero p] (h:(ν:Measure ℝ) ≪ volume) {x:Rows n p}
    (act:Active x) (t:ℝ):
    ∀ᵐ w ∂Gaussian.weights ν n, maximum .absolute (weighted (centered x) w) ≠ t := by
  obtain ⟨j,i,c⟩:=act
  have u:∀ᵐ w ∂Gaussian.weights ν n, ∀k, (∃l,centered x l k ≠ 0) →
      |component (weighted (centered x) w) k|≠t:=by
    apply ae_all_iff.mpr
    intro k
    by_cases a:∃l,centered x l k≠0
    · obtain ⟨l,b⟩:=a
      filter_upwards [column_atom h x k l b t] with w e _ using e
    exact ae_of_all _ (fun _ v=>False.elim (a v))
  filter_upwards [u,column_atom h x j i c 0] with w hw nzj
  intro e
  have le:|component (weighted (centered x) w) j| ≤ t:=
    (maximum_le_iff .absolute _ _).mp e.le j
  obtain ⟨k,_,a⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun l=>|component (weighted (centered x) w) l|)
  have b:|component (weighted (centered x) w) k|=t:=a.symm.trans e
  apply hw k _ b
  by_contra! zero
  have z:|component (weighted (centered x) w) k|=0:=by
    simp [component,weighted,zero]
  exact nzj (le_antisymm (le.trans_eq (b.symm.trans z)) (abs_nonneg _))

end Calibration
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration
open scoped Topology
variable [NeZero p]

def draw (x:Rows n p) (w:Vec n):=maximum .absolute (weighted (centered x) w)

theorem draw_m (x:Rows n p):Measurable (draw x):=
  TwoRunLaws.absolute_max_measurable.comp
    (show Measurable (weighted (centered x)) by unfold weighted;fun_prop)

theorem conditional_continuous (h:(ν:Measure ℝ) ≪ volume)
    {x:Rows n p} (act:Active x):Continuous (fun t=> wildCDF ν t x):=by
  let μ:=Gaussian.weights ν n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let D:=fun t=>{w | draw x w≤t}
  let Y:=fun t:ℝ=>(D t).indicator (fun _=> (1:ℝ))
  have m (t:ℝ):MeasurableSet (D t):=measurableSet_le (draw_m x) measurable_const
  have eq:(fun t=>wildCDF ν t x)=(fun t=>∫w,Y t w ∂μ):=by
    funext t
    unfold Y
    rw [integral_indicator (m t),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [eq,continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound:=fun _=>1) _ _ (integrable_const _)
  · filter_upwards [max_atom h act t] with w ne
    change draw x w≠t at ne
    rcases lt_or_gt_of_ne ne with a | a
    · apply (continuousAt_const (y:=(1:ℝ))).congr
      filter_upwards [lt_mem_nhds a] with u hu
      exact (indicator_of_mem (show w∈D u from (le_of_lt hu)) (fun _=> (1:ℝ))).symm
    · apply (continuousAt_const (y:=(0:ℝ))).congr
      filter_upwards [gt_mem_nhds a] with u hu
      exact (indicator_of_not_mem (show w∉D u from not_le.mpr hu) (fun _=>(1:ℝ))).symm
  · exact Eventually.of_forall fun u=>(measurable_const.indicator (m u)).aestronglyMeasurable
  · exact Eventually.of_forall fun u=>ae_of_all _ (fun w=>by
      by_cases d:w∈D u <;>simp [Y,d])

theorem nonnegative (x:Rows n p) (w:Vec n) : 0≤draw x w:=by
  obtain ⟨j,_,e⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun l=>|component (weighted (centered x) w) l|)
  exact (abs_nonneg _).trans_eq e.symm

theorem inactive_cdf {x:Rows n p} (ac:¬Active x) (ν:ProbabilityMeasure ℝ) (t:ℝ):
    wildCDF ν t x=if 0≤t then 1 else 0:=by
  letI:IsProbabilityMeasure (Gaussian.weights ν n):=Measure.pi.instIsProbabilityMeasure _
  have z:∀j i,centered x i j=0:=by simpa [Active] using ac
  change (Gaussian.weights ν n).real {w|maximum .absolute (weighted (centered x) w)≤t}=_
  simp only [maximum_le_iff,coordScore,component,weighted,z,mul_zero,Finset.sum_const_zero,
    zero_div,abs_zero,forall_const]
  split_ifs with r <;>simp [r]

open scoped Classical
theorem calibration (h:(ν:Measure ℝ) ≪ volume)
    (x:Rows n p) {a:ℝ} (ap:0<a) (au:a<1):
    wildCDF ν (fitted ν a x) x=if Active x then a else 1:=by
  classical
  let μ:=Gaussian.weights ν n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let F:=fun t=>wildCDF ν t x
  let E:={t | a≤F t}
  have ne:E.Nonempty:=by
    letI:IsProbabilityMeasure (μ.map (draw x)):=isProbabilityMeasure_map (draw_m x).aemeasurable
    have lim:=tendsto_measure_Iic_atTop (μ.map (draw x))
    rw [measure_univ] at lim
    obtain ⟨t,ht⟩:=(lim.eventually_const_lt (show ENNReal.ofReal a<1 by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num: (0:ℝ)<1)).mpr au)).exists
    rw [Measure.map_apply (draw_m x) measurableSet_Iic] at ht
    exact ⟨t,(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ht.le⟩
  have lb:0∈lowerBounds E:=by
    intro t ht
    apply le_of_not_gt
    intro neg
    have emp:{w | draw x w ≤ t}=∅:=eq_empty_iff_forall_not_mem.mpr
      (fun w hw=>not_le_of_gt neg ((nonnegative x w).trans hw))
    change a≤μ.real {w|draw x w≤t} at ht
    simp [emp,not_le.mpr ap] at ht
  have bd:BddBelow E:=⟨0,lb⟩
  change F (sInf E)=_
  split_ifs with act
  · have cm:Continuous F:=conditional_continuous h act
    have cl:IsClosed E:=isClosed_le continuous_const cm
    refine le_antisymm ?_ (cl.csInf_mem ne bd)
    apply le_of_not_gt
    intro big
    obtain ⟨l,u,b,i⟩:=mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_lt (continuous_const (y:=a)) cm).mem_nhds (x:=sInf E) big)
    obtain ⟨v,lv,vl⟩:=exists_between b.1
    have mem:v∈E:=(show a<F v from i ⟨lv,vl.trans b.2⟩).le
    exact not_le.mpr vl (csInf_le bd mem)
  · exact (inactive_cdf act ν _).trans (if_pos (le_csInf ne lb))

end Calibration
end SelfNormalized.WildCube.Observed
end
end

/-! ## Constant arrays and signed disagreement at the fitted cutoff -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration

def rowEq (j:Fin p) (y:ℝ):Set (Vec p):={x | x j=y}

theorem rowEq_m (j:Fin p) (y:ℝ):MeasurableSet (rowEq j y):=
  measurableSet_eq_fun (measurable_pi_apply j) measurable_const

/-- A single frequency in a single coordinate suffices for the atom bound. -/
theorem one_atom (h:projectedGap P m b ρ) (mp:1≤m) (j:Fin p) (y:ℝ):
    (P:Measure (Vec p)).real (rowEq j y)≤(1+ρ)/2:=by
  let μ:Measure (Vec p):=P
  let g:=fun t:ℝ=>Complex.exp (Complex.I*((b*t:ℝ):ℂ))
  have ng (t:ℝ):‖g t‖=1:=by simp [g,Complex.norm_exp]
  let f:=fun x:Vec p=>g (x j)
  have nf:‖∫ x,f x ∂μ‖≤ρ:=by
    have q:=h {j} (Finset.singleton_nonempty _) (by simpa using mp)
      (fun _=>b) (fun _=>0) (by simp)
    simpa [f,g,μ] using q
  let A:=rowEq j y
  have am:MeasurableSet A:=rowEq_m j y
  have i:Integrable f μ:=by
    apply (integrable_const (1:ℝ)).mono' (show Measurable f by unfold f g;fun_prop).aestronglyMeasurable
    exact ae_of_all _ (fun x=>(ng _).le)
  have u:Integrable (Aᶜ.indicator (fun _=>(2:ℝ))) μ:=(integrable_const _).indicator am.compl
  have v:∀ᵐ x ∂μ,‖g y-f x‖≤Aᶜ.indicator (fun _=>(2:ℝ)) x:=by
    filter_upwards with x
    by_cases w:x∈A
    · rw [indicator_of_not_mem (show x∉Aᶜ from not_not.mpr w)]
      change x j=y at w
      simp only [f,w,sub_self,norm_zero,le_refl]
    · rw [indicator_of_mem (show x∈Aᶜ from w)]
      exact (norm_sub_le ..).trans (by rw [ng,show ‖f x‖=1 from ng _];norm_num)
  have q:=norm_integral_le_of_norm_le u v
  rw [integral_sub (integrable_const _) i,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator am.compl,setIntegral_const,smul_eq_mul,measureReal_compl am,measureReal_univ_eq_one] at q
  have l:=norm_sub_norm_le (g y) (∫ x,f x ∂μ)
  rw [ng] at l
  change μ.real A≤_
  linarith

end Calibration
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration

def flat (n p:ℕ):Set (Rows n p):={x|¬Active x}

theorem flat_m (n p:ℕ):MeasurableSet (flat n p):=by
  have e:flat n p=⋂j,⋂i,{x:Rows n p|centered x i j=0}:=by ext x;simp [flat,Active]
  rw [e]
  exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun i=>
    measurableSet_eq_fun (show Measurable (fun x:Rows n p=>centered x i j) by unfold centered;fun_prop)
      measurable_const

/-- Freeze the first row, then integrate the other n−1 independent rows.
The probability is bounded without paying a factor for the number of columns. -/
theorem flat_mass [NeZero n] [NeZero p] (h:projectedGap P m b ρ) (mp:1≤m):
    (sample P n).real (flat n p) ≤ ((1+ρ)/2)^(n-1):=by
  cases n with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>
    let μ:Measure (Vec p):=P
    let j:Fin p:=0
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>Vec p) 0
    have a:MeasurePreserving e (sample P (n+1)) (μ.prod (sample P n)):=
      measurePreserving_piFinSuccAbove (α:=fun _=>Vec p) (fun _=>μ) 0
    let A:=e.symm ⁻¹' flat (n+1) p
    have mA:MeasurableSet A:=(flat_m _ _).preimage e.symm.measurable
    have eq:(sample P (n+1)) (flat (n+1) p)=(μ.prod (sample P n)) A:=by
      exact (MeasurePreserving.symm e a).measure_preimage (flat_m _ _).nullMeasurableSet |>.symm
    let c:=(1+ρ)/2
    have cp:0≤c:=measureReal_nonneg.trans (one_atom h mp j 0)
    have q (x:Vec p):(sample P n) (Prod.mk x ⁻¹' A)≤ ENNReal.ofReal (c^n):=by
      have sub:Prod.mk x ⁻¹' A⊆Set.univ.pi (fun _:Fin n=>rowEq j (x j)):=by
        intro w hw k _
        have z:∀l,centered (e.symm (x,w)) l j=0:=fun l=>by
          by_contra nz
          exact hw ⟨j,l,nz⟩
        have v: e.symm (x,w) ((0:Fin (n+1)).succAbove k) j=e.symm (x,w) 0 j:=
          (sub_eq_zero.mp (z _)).trans (sub_eq_zero.mp (z _)).symm
        change w k j=x j
        simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using v
      apply (measure_mono sub).trans
      rw [sample,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ENNReal.ofReal_pow cp]
      exact pow_le_pow_left' ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) cp).mpr
        (one_atom h mp j (x j))) _
    have l: (μ.prod (sample P n)) A ≤ ENNReal.ofReal (c^n):=by
      rw [Measure.prod_apply mA]
      apply (lintegral_mono q).trans_eq
      simp
    rw [Measure.real_def,eq,Nat.add_sub_cancel]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans_eq (ENNReal.toReal_ofReal (pow_nonneg cp _))

end Calibration
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration
variable [NeZero p]
open scoped Classical

def trial (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n:ℕ) :=
  (sample P n).prod (Gaussian.weights ν n)

def testObs (ν:ProbabilityMeasure ℝ) (a:ℝ) : Set (Rows n p × Vec n):=
  {w| maximum .absolute w.1≤fitted ν a w.1}

def testRep (ν:ProbabilityMeasure ℝ) (a:ℝ) : Set (Rows n p × Vec n):=
  {w| draw w.1 w.2≤fitted ν a w.1}

/-- Signed difference of the two types of disagreement at the same random
cutoff. The multiplier here is one independent draw from the fitted law. -/
def imbalance (ν:ProbabilityMeasure ℝ) (P:RowLaw p) (n:ℕ) (a:ℝ):=
  (trial ν P n).real (testObs ν a \ testRep ν a)-
    (trial ν P n).real (testRep ν a \ testObs ν a)

theorem testRep_m (ν:ProbabilityMeasure ℝ) {a:ℝ} (ap:0<a) (au:a<1):
    MeasurableSet (testRep (n:=n) (p:=p) ν a):=by
  have m:Measurable (fun w:Rows n p × Vec n=>weighted (centered w.1) w.2):=by
    unfold weighted centered;fun_prop
  exact measurableSet_le (TwoRunLaws.absolute_max_measurable.comp m)
    ((fitted_measurable ν ap au).comp measurable_fst)

theorem rep_mass (h:(ν:Measure ℝ) ≪ volume) (P:RowLaw p) (n:ℕ) {a:ℝ} (ap:0<a) (au:a<1):
    (trial ν P n).real (testRep ν a)=a+(1-a)*(sample P n).real (flat n p):=by
  let μ:=sample P n
  let W:=Gaussian.weights ν n
  let E:=testRep (n:=n) (p:=p) ν a
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure W:=Measure.pi.instIsProbabilityMeasure _
  let f:=E.indicator (fun _=>(1:ℝ))
  have me:MeasurableSet E:=testRep_m ν ap au
  have i:Integrable f (μ.prod W):=(integrable_const _).indicator me
  have calcF (x:Rows n p): (∫w,f (x,w) ∂W)=a+(flat n p).indicator (fun _=>1-a) x:=by
    change (∫w,(Prod.mk x ⁻¹' E).indicator (fun _=>(1:ℝ)) w ∂W)=_
    rw [integral_indicator (me.preimage measurable_prodMk_left),setIntegral_const,smul_eq_mul,mul_one]
    change wildCDF ν (fitted ν a x) x=_
    rw [calibration h x ap au]
    by_cases act:Active x <;> simp [flat,act]
  change (μ.prod W).real E=_
  have eq:(μ.prod W).real E=∫z,f z ∂μ.prod W:=by
    rw [show f=E.indicator (fun _=>(1:ℝ)) from rfl,integral_indicator me,setIntegral_const,
      smul_eq_mul,mul_one]
  rw [eq,integral_prod _ i]
  simp only [calcF]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator (flat_m _ _)),
    integral_indicator (flat_m _ _),setIntegral_const,smul_eq_mul,integral_const,
    measureReal_univ_eq_one,one_smul,mul_comm _ (1-a)]

theorem calibration_identity (h:(ν:Measure ℝ) ≪ volume)
    (P:RowLaw p) (n:ℕ) {a:ℝ} (ap:0<a) (au:a<1):
    signedError ν n P a=imbalance ν P n a+(1-a)*(sample P n).real (flat n p):=by
  let μ:=trial ν P n
  let S:=testObs (n:=n) (p:=p) ν a
  let T:=testRep (n:=n) (p:=p) ν a
  letI:IsProbabilityMeasure (Gaussian.weights ν n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure μ:=by unfold μ trial;infer_instance
  have sm:MeasurableSet S:=(accept_measurable ν ap au).preimage measurable_fst
  have tm:MeasurableSet T:=testRep_m ν ap au
  have repr:μ.real T=a+(1-a)*(sample P n).real (flat n p):=rep_mass h P n ap au
  have obs:μ.real S=signedError ν n P a+a:=by
    change μ.real (Prod.fst ⁻¹' {x:Rows n p|wildSingle ν .absolute x a})=_
    rw [signedError,sub_add_cancel]
    unfold μ trial
    rw [←Set.prod_univ,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    rfl
  have eq (U V:Set (Rows n p × Vec n)) (u:MeasurableSet U) (v:MeasurableSet V):
      μ.real (U \ V)+μ.real (U∩V)=μ.real U:=by
    rw [←measureReal_union (show Disjoint (U \ V) (U∩V) from
      Set.disjoint_left.mpr fun _ x y=>x.2 y.2) (u.inter v)]
    congr 1
    ext z;simp
  have f:=eq S T sm tm
  have g:=eq T S tm sm
  rw [inter_comm T S] at g
  change _=μ.real (S \ T)-μ.real (T \ S)+_
  linarith

end Calibration
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Calibration
variable [NeZero n] [NeZero p]

theorem correction (par:Parameters ν B η β M κ K b ρ)
    {S:ℝ} (sp:0<S) (data:Data S M κ K b ρ n P) {a:ℝ} (ha:a∈Icc η (1-η)):
    signedError ν n P a - imbalance ν P n a ∈
      Icc (0:ℝ) ((1-a)*((1+ρ)/2)^(n-1)) := by
  have ap:=par.eta_pos.trans_le ha.1
  have au:a<1:=by linarith [ha.2,par.eta_pos]
  have pos:0<S*(1+log (n:ℝ)):=mul_pos sp
    (add_pos_of_pos_of_nonneg one_pos (log_nonneg (by exact_mod_cast NeZero.pos n)))
  have q:=flat_mass (n:=n) data.gap (Nat.ceil_pos.mpr pos)
  rw [calibration_identity par.weights.1 P n ap au,add_sub_cancel_left]
  exact ⟨mul_nonneg (sub_nonneg.mpr au.le) measureReal_nonneg,
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr au.le)⟩

theorem geom {q:ℝ} (lo:0≤q) (hi:q<1) (n:ℕ) [NeZero n]:
    q^(n-1)≤(1/(1-q))*(1/n):=by
  have h (m:ℕ):((m:ℝ)+1)*(1-q)*q^m≤1-q^(m+1):=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [Nat.cast_succ,pow_succ _ (m+1)]
      have d:=mul_le_mul_of_nonneg_right ih lo
      have e:=mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr (pow_le_one₀ lo hi.le (n:=m+1)))
      simp only [pow_succ] at d e ⊢
      linarith only [d,e]
  have n1:1≤n:=NeZero.pos n
  have f:=h (n-1)
  rw [Nat.cast_sub n1,Nat.cast_one,sub_add_cancel] at f
  have np:0<(n:ℝ):=by exact_mod_cast n1
  rw [div_mul_div_comm,one_mul,le_div_iff₀ (mul_pos (sub_pos.mpr hi) np)]
  linarith only [f,pow_nonneg lo (n-1+1)]

def cost (ρ:ℝ):=1/(1-(1+ρ)/2)

theorem bound (par:Parameters ν B η β M κ K b ρ)
    {S:ℝ} (sp:0<S) (data:Data S M κ K b ρ n P) {a:ℝ} (ha:a∈Icc η (1-η)):
    |signedError ν n P a - imbalance ν P n a| ≤ cost ρ*(1/n) := by
  have c:=correction par sp data ha
  rw [abs_of_nonneg c.1]
  have u:0≤(1+ρ)/2:=by linarith [par.gap_lo]
  exact (c.2.trans (mul_le_of_le_one_left (pow_nonneg u _)
    (by linarith [ha.1,par.eta_pos]))).trans (geom u (by linarith [par.gap_hi]) n)

/-- Two mutually exclusive events in one joint experiment. The bound
requires cancellation only after the two probabilities are subtracted. -/
def Balance (r:ℕ→ℕ→ℝ) (ν:ProbabilityMeasure ℝ) (η β M κ K b ρ:ℝ) : Prop:=
  ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p], (p:ℝ)≤exp ((n:ℝ)^β) →
    ∀ P:RowLaw p,Data S M κ K b ρ n P →
    ∀ a∈Icc η (1-η), |imbalance ν P n a|≤C*r n p

theorem reduction (par:Parameters ν B η β M κ K b ρ) {r:ℕ→ℕ→ℝ}
    (floor:∀(n p:ℕ)[NeZero n][NeZero p],1/(n:ℝ)≤r n p):
    Upper r ν η β M κ K b ρ ↔ Balance r ν η β M κ K b ρ:=by
  have cp:0<cost ρ:=one_div_pos.mpr (by linarith [par.gap_hi])
  constructor
  · rintro ⟨C,S,c,s,h⟩
    refine ⟨C+cost ρ,S,add_pos c cp,s,?_⟩
    intro n p _ _ dim P data a ha
    have u:=(uniform_iff par.eta_pos par.eta_lt P).mp (h n p dim P data) a ha
    have v:=(bound par s data ha).trans (mul_le_mul_of_nonneg_left (floor n p) cp.le)
    rw [add_mul]
    rw [abs_sub_comm] at v
    calc
      _=|signedError ν n P a+(imbalance ν P n a-signedError ν n P a)|:=by ring_nf
      _≤_ := (abs_add_le ..).trans (add_le_add u v)
  · rintro ⟨C,S,c,s,h⟩
    refine ⟨C+cost ρ,S,add_pos c cp,s,?_⟩
    intro n p _ _ dim P data
    apply (uniform_iff par.eta_pos par.eta_lt P).mpr
    intro a ha
    have u:=h n p dim P data a ha
    have v:=(bound par s data ha).trans (mul_le_mul_of_nonneg_left (floor n p) cp.le)
    rw [add_mul]
    calc
      _=|imbalance ν P n a+(signedError ν n P a-imbalance ν P n a)|:=by ring_nf
      _≤_ := (abs_add_le ..).trans (add_le_add u v)

theorem relaxed_iff (par:Parameters ν B η β M κ K b ρ):
    Upper relaxed ν η β M κ K b ρ ↔ Balance relaxed ν η β M κ K b ρ:=by
  apply reduction par
  intro n p _ _
  have l:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  have w:=log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact (one_le_pow₀ l).trans (le_add_of_nonneg_right (by positivity))

end Calibration
end SelfNormalized.WildCube.Observed
end
end

/-! ## Vanishing joint third moments and the original target -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}

theorem as_factor (i:Fin (p+p)):
    ∃ j:Fin p,∃ f:ℝ→ℝ,∀z:Vec p × ℝ,coupledRow z i=z.1 j*f z.2:=by
  induction i using Fin.addCases with
  | left i=>exact ⟨i,fun _=>1,fun z=>by simp [coupledRow]⟩
  | right i=>exact ⟨i,id,fun z=>by simp only [coupledRow, Fin.append_right,id_eq]⟩

theorem joint_third (ν:ProbabilityMeasure ℝ) (zero:RetainedJoin.third P):
    RetainedJoin.third (law P ν):=by
  intro i j k
  obtain ⟨a,f,hf⟩:=as_factor i
  obtain ⟨b,g,hg⟩:=as_factor j
  obtain ⟨c,l,hl⟩:=as_factor k
  have e (z:Vec p × ℝ):coupledRow z i*coupledRow z j*coupledRow z k=
      (z.1 a*z.1 b*z.1 c)*(f z.2*g z.2*l z.2):=by rw [hf,hg,hl];ring
  change (∫y,y i*y j*y k ∂(base P ν).map coupledRow)=0
  rw [integral_map coupled_meas.aemeasurable
    (show Measurable (fun y:Vec (p+p)=>y i*y j*y k) by fun_prop).aestronglyMeasurable]
  simp_rw [e]
  rw [integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=(ν:Measure ℝ))
      (fun x=>x a*x b*x c) (fun w=>f w*g w*l w),zero a b c,zero_mul]

/-- The zero joint skewness estimate for every fixed power. -/
def ZeroRate (ν:ProbabilityMeasure ℝ) (k:ℕ) (M κ K b ρ:ℝ) : Prop :=
  ∃ C L:ℝ,0<C ∧ 0<L ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
    (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ), Data L M κ K b ρ n P →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → RetainedJoin.third P →
    ∀ S T, Test S → Test T →
    |mixed ν P n k S T - G A S*(G A T)^k| ≤ C*Dense.target n p

theorem zero_induction (h:matching ν B) (kp:0<κ) (Kp:0<K) (k:ℕ) :
    ∀ (M b ρ:ℝ),0≤M → 0<b → 0≤ρ → ρ<1 → ZeroRate ν k M κ K b ρ := by
  induction k with
  | zero =>
    intro M b ρ mp bp r0 r1
    obtain ⟨C,L,cp,lp,H⟩:=Dense.zero_rate mp kp Kp bp r0 r1
    refine ⟨C,L,cp,lp,?_⟩
    intro n p _ _ P A data fac z S T s _
    rw [mixed_zero ν P n (RowCoefficient.rectangleMeas s.rect),pow_zero,mul_one,G_eq A s]
    exact H n p P A data fac z S s.rect
  | succ k ih =>
    intro M b ρ mp bp r0 r1
    have gap:=new_bounds B r0 r1
    obtain ⟨C,L,cp,lp,H⟩:=ih (M*(1+B^4)) (3*b) (newGap B ρ)
      (by positivity) (by positivity) gap.1 gap.2
    refine ⟨C*4,L,by positivity,lp,?_⟩
    intro n p _ _ P A data fac z S T s t
    letI:NeZero (p+p):=⟨by have :=NeZero.pos p;omega⟩
    have q:=H n (p+p) (law P ν) (twin A) (joint_data h mp bp r1 data)
      (joint_factor h fac) (joint_third ν z) (tensor S T) (firstTest T)
      (tensor_test s t) (tensor_test t (all_test p))
    have one:G A Set.univ=1:=measureReal_univ_eq_one
    rw [firstTest,G_tensor A s t,G_tensor A t (all_test p),one,mul_one] at q
    rw [mixed_step ν P n k (RowCoefficient.rectangleMeas s.rect) (RowCoefficient.rectangleMeas t.rect),
      pow_succ',←mul_assoc]
    exact q.trans ((mul_le_mul_of_nonneg_left Dense.twice_target cp.le).trans_eq (mul_assoc _ _ _).symm)

theorem mixed_zero_skew (h:Parameters ν B η β M κ K b ρ) (k:ℕ) :
    ZeroRate ν k M κ K b ρ :=
  zero_induction h.weights h.lower (h.lower.trans_le h.ordered)
    k M b ρ h.moment h.freq_pos h.gap_lo h.gap_hi

theorem original_iff :
    Theorem43Single ↔ ∀ (ν:ProbabilityMeasure ℝ) (B η β M κ K b ρ:ℝ),
      Parameters ν B η β M κ K b ρ →
        Calibration.Balance bandRemainder ν η β M κ K b ρ:=by
  rw [Cone.single_iff_upper]
  exact forall_congr' fun ν=>forall_congr' fun B=>forall_congr' fun η=>
    forall_congr' fun β=>forall_congr' fun M=>forall_congr' fun κ=>forall_congr' fun K=>
    forall_congr' fun b=>forall_congr' fun ρ=>forall_congr' fun par=>
      Calibration.reduction par fun n p _ _=>(Cone.lower_band n p).1

end SelfNormalized.WildCube.Observed
end
end

/-! ## What deterministic-radius moments can imply -/

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Obstruction
open scoped Classical

/-- A scalar rank uniformly distributed on (0,1], with an independent fair sign.
All expectations below integrate the two sign outcomes with equal weight. -/
def cdf (t:ℝ) := min 1 (max 0 t)
def tent (t:ℝ) := min 1 (min (4*t) (4*(1-t)))
def shape (z t:ℝ) := cdf t+z*tent (cdf t)
def band (h:ℝ) := Ioc (1/2:ℝ) (1/2+h)
def shift (h u:ℝ) := if u∈band h then h else 0
def fit (h u t:ℝ) := shape (shift h u) t
def other (h u t:ℝ) := shape (-(shift h u)) t

theorem clamp (t:ℝ) : cdf t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem tent_range {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : tent t∈Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2])),min_le_left ..⟩
theorem cdf_eq {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : cdf t=t:=by
  rw [cdf,max_eq_right ht.1,min_eq_right ht.2]

theorem shape_cont (z:ℝ) : Continuous (shape z) := by unfold shape cdf tent;fun_prop

theorem slope_tent {s t:ℝ} (le:s≤t) : |tent t-tent s|≤4*(t-s):=by
  unfold tent
  apply abs_sub_le_iff.mpr
  constructor <;>simp only [min_def] <;>split_ifs <;>linarith

theorem shape_bounds {s t z:ℝ} (sz:|z|≤1/8) (st:s≤t) :
    (cdf t-cdf s)/2 ≤ shape z t-shape z s ∧
    shape z t-shape z s ≤ 3*(cdf t-cdf s)/2 := by
  have mon:cdf s≤cdf t:=min_le_min le_rfl (max_le_max le_rfl st)
  have h:=mul_le_mul sz (slope_tent mon) (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at h
  unfold shape
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem shape_low {t:ℝ} (z:ℝ) (h:t≤0): shape z t=0:=by
  unfold shape cdf tent;rw [max_eq_left h];norm_num

theorem shape_high {t:ℝ} (z:ℝ) (h:1≤t): shape z t=1:=by
  unfold shape cdf tent;rw [min_eq_left (h.trans (le_max_right ..))];norm_num

theorem shape_range {z:ℝ} (sz:|z|≤1/8) (t:ℝ):shape z t∈Icc (0:ℝ) 1:=by
  have mon:Monotone (shape z):=by
    intro x y h
    have u:cdf x≤cdf y:=min_le_min le_rfl (max_le_max le_rfl h)
    linarith [(shape_bounds sz h).1]
  exact ⟨(shape_low z (min_le_left 0 t)).symm.le.trans (mon (min_le_right ..)),
    (mon (le_max_left ..)).trans (shape_high z (le_max_right t 1)).le⟩

/-- The infimum is the same left-quantile convention as in the bootstrap. -/
def median (z:ℝ) := sInf {t:ℝ | 1/2≤shape z t}
theorem median_eq {z:ℝ} (sz:|z|≤1/8) : median z=1/2-z := by
  let a:ℝ:=(1:ℝ)/2-z
  have lo:(1:ℝ)/4≤a:=by unfold a;linarith [(abs_le.mp sz).2]
  have hi:a≤(3:ℝ)/4:=by unfold a;linarith [(abs_le.mp sz).1]
  have ac:a∈Icc (0:ℝ) 1:=⟨le_trans (by norm_num) lo,hi.trans (by norm_num)⟩
  have q:shape z a=1/2:=by
    rw [shape,cdf_eq ac,tent]
    have d:1≤4*a:=by unfold a;linarith [(abs_le.mp sz).2]
    have e:1≤4*(1-a):=by unfold a;linarith [(abs_le.mp sz).1]
    rw [min_eq_left (le_min d e)]
    unfold a;ring
  apply IsLeast.csInf_eq
  refine ⟨q.ge,?_⟩
  intro b hb
  change 1/2≤shape z b at hb
  change a≤b
  apply le_of_not_gt
  intro bad
  have w:= (shape_bounds sz bad.le).1
  rw [q,cdf_eq ac] at w
  have lt:cdf b<a:=(min_le_right ..).trans_lt (max_lt (lt_of_lt_of_le (by norm_num) lo) bad)
  have pos:=half_pos (sub_pos.mpr lt)
  exact (not_lt_of_ge hb) (by linarith only [w,pos])
end Obstruction

end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Obstruction
open scoped Classical

theorem shift_range {h:ℝ} (hn:0≤h) (u:ℝ) : |shift h u|≤h := by
  unfold shift;split <;>simp [hn,abs_of_nonneg hn]

theorem centered (h u t:ℝ): (fit h u t+other h u t)/2=cdf t := by
  unfold fit other shape;ring

theorem power_error {r d:ℝ} (hr:r∈Icc (0:ℝ) 1)
    (ap:r+d∈Icc (0:ℝ) 1) (am:r-d∈Icc (0:ℝ) 1) (k:ℕ):
    |((r+d)^k+(r-d)^k)/2-r^k|≤(k:ℝ)^2*d^2 := by
  have diff (a b:ℝ) (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1) :
      ∀k:ℕ,|a^k-b^k|≤k*|a-b|:=by
    intro l
    induction l with
    | zero =>simp
    | succ l ih =>
      have u:=mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (a^l-b^l))
      have w:=mul_le_mul_of_nonneg_right (pow_le_one₀ hb.1 hb.2 (n:=l)) (abs_nonneg (a-b))
      have q:=abs_add_le (a*(a^l-b^l)) (b^l*(a-b))
      rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (pow_nonneg hb.1 _)] at q
      rw [show a^(l+1)-b^(l+1)=a*(a^l-b^l)+b^l*(a-b) by ring,Nat.cast_succ]
      linarith only [u,w,q,ih]
  induction k with
  | zero=>norm_num
  | succ k ih =>
    let b:=((r+d)^k+(r-d)^k)/2-r^k
    let z:=(r+d)^k-(r-d)^k
    have a:r*|b|≤(k:ℝ)^2*d^2:=(mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ih
    have u:|z|≤(k:ℝ)*(2*|d|):=by
      have q:=diff _ _ ap am k
      rw [show r+d-(r-d)=2*d by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
      exact q
    have v:=mul_le_mul_of_nonneg_left u (abs_nonneg d)
    rw [show |d| *((k:ℝ)*(2*|d|))=(k:ℝ)*2*d^2 by
        rw [←sq_abs d];ring] at v
    rw [show ((r+d)^(k+1)+(r-d)^(k+1))/2-r^(k+1)=r*b+d*z/2 by unfold b z;ring,
      Nat.cast_succ]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hr.1,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a,v,mul_nonneg (Nat.cast_nonneg k) (sq_nonneg d),sq_nonneg d]

def residualMoment (h t:ℝ) (k:ℕ) :=
  (shape h t^k+shape (-h) t^k)/2-(cdf t)^k

theorem small_moments {h:ℝ} (hn:0≤h) (hu:h≤1/8) (t:ℝ) (k:ℕ) :
    |residualMoment h t k|≤(k:ℝ)^2*h^2 := by
  have b:=tent_range (clamp t)
  have hp:|h|≤1/8:=(abs_of_nonneg hn).trans_le hu
  have ap:=shape_range hp t
  have am:=shape_range ((abs_neg h).trans_le hp) t
  have s:shape (-h) t=cdf t-h*tent (cdf t):=by unfold shape;ring
  rw [s] at am
  unfold residualMoment;rw [s]
  apply (power_error (clamp t) ap am k).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg hn b.1) (mul_le_of_le_one_right hn b.2) _

end Obstruction
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Obstruction
open scoped Classical

def support : Set ℝ:=Ioc 0 1

theorem band_volume {h:ℝ} (hn:0≤h) : volume.real (band h)=h:=by
  rw [band,Real.volume_real_Ioc]
  simp [hn]

def localized (h t:ℝ) (k:ℕ) (E:Set ℝ) :=
  ∫u in E∩support, ((fit h u t)^k+(other h u t)^k)/2-(cdf t)^k

/-- This bound holds for every event of the observed rank and every power.
For the first power the discrepancy is exactly zero. -/
theorem moment_control {h:ℝ} (hn:0≤h) (hu:h≤1/8) (t:ℝ) (k:ℕ) (E:Set ℝ):
    |localized h t k E|≤(k:ℝ)^2*h^3 := by
  let z:=residualMoment h t k
  have e:(fun u=>((fit h u t)^k+(other h u t)^k)/2-(cdf t)^k)=
      (band h).indicator (fun _=>z):=by
    funext u
    by_cases a:u∈band h
    · rw [indicator_of_mem a];simp only [z,residualMoment,fit,other,shift,if_pos a]
    rw [indicator_of_not_mem a]
    simp only [fit,other,shift,if_neg a,neg_zero,shape,zero_mul,add_zero]
    ring
  have mv:volume.real ((E∩support)∩band h)≤h:=
    (measureReal_mono (μ:=(volume:Measure ℝ)) (inter_subset_right : (E∩support)∩band h⊆band h)
      (by unfold band;exact measure_Ioc_lt_top.ne)).trans_eq (band_volume hn)
  rw [localized,e,setIntegral_indicator (by unfold band; exact measurableSet_Ioc),setIntegral_const,
    smul_eq_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
  apply (mul_le_mul mv (small_moments hn hu t k) (abs_nonneg z) hn).trans_eq
  ring

theorem first_exact (h t:ℝ) (E:Set ℝ):localized h t 1 E=0:=by
  simp [localized,centered]

def mse (h t:ℝ) := ∫u in support, ((fit h u t-cdf t)^2+(other h u t-cdf t)^2)/2

theorem mse_formula {h:ℝ} (hn:0≤h) (hu:h≤1/8) (t:ℝ):
    mse h t=h^3*(tent (cdf t))^2:=by
  let a:=(h*tent (cdf t))^2
  have e:(fun u=>((fit h u t-cdf t)^2+(other h u t-cdf t)^2)/2)=
      (band h).indicator (fun _=>a):=by
    funext u;unfold fit other shape shift
    by_cases b:u∈band h
    · rw [indicator_of_mem b,if_pos b];unfold a;ring
    rw [indicator_of_not_mem b,if_neg b];ring
  have sub:band h⊆support:=by
    intro u b;exact ⟨by linarith [b.1],by linarith [b.2]⟩
  rw [mse,e,setIntegral_indicator (by unfold band;exact measurableSet_Ioc),
    inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul,band_volume hn]
  unfold a;ring

def acceptance (h:ℝ) :=
  (volume.real {u∈support | u≤median (shift h u)}+
    volume.real {u∈support | u≤median (-(shift h u))})/2

theorem coverage_gap {h:ℝ} (hn:0≤h) (hu:h≤1/8):
    acceptance h-1/2=h/2 := by
  have a:{u∈support | u≤median (shift h u)}=Ioc (0:ℝ) (1/2):=by
    ext u;rw [mem_setOf_eq,median_eq ((shift_range hn u).trans hu)]
    simp only [support,shift,band,mem_Ioc]
    split_ifs with w
    · constructor
      · rintro ⟨_,q⟩;linarith [w.1]
      · rintro ⟨_,q⟩;linarith [w.1]
    constructor
    · rintro ⟨⟨d,_⟩,q⟩;exact ⟨d,by linarith⟩
    · rintro ⟨d,q⟩;exact ⟨⟨d,by linarith⟩,by linarith⟩
  have b:{u∈support | u≤median (-(shift h u))}=Ioc (0:ℝ) (1/2+h):=by
    ext u;rw [mem_setOf_eq,median_eq ((abs_neg _).trans_le ((shift_range hn u).trans hu))]
    simp only [support,shift,band,mem_Ioc]
    split_ifs with w
    · constructor
      · rintro ⟨⟨d,_⟩,_⟩;exact ⟨d,w.2⟩
      · rintro ⟨d,q⟩;exact ⟨⟨d,by linarith⟩,by linarith⟩
    constructor
    · rintro ⟨⟨d,_⟩,q⟩;exact ⟨d,by linarith⟩
    · rintro ⟨d,q⟩
      have f:u≤1/2:=le_of_not_gt fun l=>w ⟨l,q⟩
      exact ⟨⟨d,by linarith⟩,by linarith⟩
  rw [acceptance,a,b,Real.volume_real_Ioc,Real.volume_real_Ioc]
  norm_num
  rw [max_eq_left (by linarith)]
  ring

end Obstruction
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Obstruction

/-- A single constant works for all powers, even when their order depends on h. -/
theorem uniform_power {h:ℝ} (hn:0≤h) (hu:h≤1/8) (t:ℝ) (k:ℕ):
    |residualMoment h t k|≤32*h^2 := by
  let x:=shape h t
  let y:=shape (-h) t
  let r:=cdf t
  let d:=h*tent r
  have r0:0≤r:=(clamp t).1
  have r1:r≤1:=(clamp t).2
  have v:=tent_range (clamp t)
  have d0:0≤d:=mul_nonneg hn v.1
  have d1:d≤4*h*(1-r):=by
    have l:tent r≤4*(1-r):=(min_le_right ..).trans (min_le_right ..)
    exact (mul_le_mul_of_nonneg_left l hn).trans_eq (by ring)
  have d2:d≤(1-r)/2:=by linarith only [d1,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr r1)]
  have x0:0≤x:=add_nonneg r0 d0
  have ye:y=r-d:=by unfold y shape d r;ring
  have xe:x=r+d:=rfl
  have hp:|h|≤1/8:=(abs_of_nonneg hn).trans_le hu
  have yy:y∈Icc (0:ℝ) 1:=shape_range ((abs_neg _).trans_le hp) _
  have claim (m:ℕ): |x^m-y^m|≤16*h ∧ |(x^m+y^m)/2-r^m|≤32*h^2:=by
    induction m with
    | zero=>norm_num; constructor <;>positivity
    | succ m ih=>
      constructor
      · rw [show x^(m+1)-y^(m+1)=x*(x^m-y^m)+2*d*y^m by
          rw [xe,ye];ring]
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg x0,abs_of_nonneg (show 0≤2*d*y^m from
          mul_nonneg (by positivity) (pow_nonneg yy.1 _))]
        have l:=mul_le_mul_of_nonneg_left ih.1 x0
        have u:=mul_le_of_le_one_right (show 0≤2*d by positivity) (pow_le_one₀ yy.1 yy.2 (n:=m))
        rw [xe] at l ⊢
        linarith only [l,u,d1,mul_le_mul_of_nonneg_right d2 hn]
      · rw [show (x^(m+1)+y^(m+1))/2-r^(m+1)=r*((x^m+y^m)/2-r^m)+d*(x^m-y^m)/2 by
          rw [xe,ye];ring]
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg r0,abs_div,abs_mul,abs_of_nonneg d0,
          abs_of_pos (by norm_num:(0:ℝ)<2)]
        linarith only [mul_le_mul_of_nonneg_left ih.2 r0,mul_le_mul_of_nonneg_left ih.1 d0,
          mul_le_mul_of_nonneg_right d1 hn]
  exact (claim k).2

end Obstruction
end SelfNormalized.WildCube.Observed
end
end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Observed
open Experiments Specification Replica
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
namespace Obstruction
open scoped Classical

theorem uniform_control {h:ℝ} (hn:0≤h) (hu:h≤1/8) (t:ℝ) (k:ℕ) (E:Set ℝ):
    |localized h t k E|≤32*h^3 := by
  let z:=residualMoment h t k
  have e:(fun u=>((fit h u t)^k+(other h u t)^k)/2-(cdf t)^k)=
      (band h).indicator (fun _=>z):=by
    funext u
    by_cases a:u∈band h
    · rw [indicator_of_mem a];simp only [z,residualMoment,fit,other,shift,if_pos a]
    rw [indicator_of_not_mem a]
    simp only [fit,other,shift,if_neg a,neg_zero,shape,zero_mul,add_zero]
    ring
  have mv:volume.real ((E∩support)∩band h)≤h:=
    (measureReal_mono (μ:=(volume:Measure ℝ)) (inter_subset_right : (E∩support)∩band h⊆band h)
      (by unfold band;exact measure_Ioc_lt_top.ne)).trans_eq (band_volume hn)
  rw [localized,e,setIntegral_indicator (by unfold band; exact measurableSet_Ioc),setIntegral_const,
    smul_eq_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
  apply (mul_le_mul mv (uniform_power hn hu t k) (abs_nonneg z) hn).trans_eq
  ring


/-- No rate linear in the moment budget follows from these bounds, even
with exact cancellation of the signed first moment on every observed event.
The example is an abstract fitted law, not a wild multiplier construction. -/
theorem no_linear (C:ℝ) (cp:0<C) :
    ∃ h:ℝ, 0<h ∧ h≤1/8 ∧
      (∀ t E,localized h t 1 E=0) ∧
      (∀ t k E,|localized h t k E|≤32*h^3) ∧
      (∀ t,mse h t≤h^3) ∧ C*(32*h^3) < |acceptance h-1/2|:=by
  let h:=1/(128*(C+1))
  have hp:0<h:=by unfold h;positivity
  have hu:h≤1/8:=by unfold h;rw [div_le_iff₀ (by positivity)];linarith
  refine ⟨h,hp,hu,first_exact h,uniform_control hp.le hu,?_,?_⟩
  · intro t
    rw [mse_formula hp.le hu]
    have v:=tent_range (clamp t)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ v.1 v.2)
  rw [coverage_gap hp.le hu,abs_of_pos (by positivity)]
  have eq:128*(C+1)*h=1:=by unfold h;field_simp
  have ch:32*C*h<1/2:=by linarith
  have hh:h^3≤h^2:=by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg h)]
  linarith only [mul_lt_mul_of_pos_right ch hp,mul_le_mul_of_nonneg_left hh cp.le]
end Obstruction
end SelfNormalized.WildCube.Observed
end
end
