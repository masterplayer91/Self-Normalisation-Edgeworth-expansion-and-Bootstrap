import Theorem43SingleFixed

/-!
# Coverage of the ordinary single wild bootstrap for absolute maxima

The main statements are in SelfNormalized.WildCube.Dense.
* gaussian_coverage gives a uniform bound at and above a polynomial
  dimension threshold, with arbitrary Gaussian correlation subject to
  the population spectral bounds. gaussian_exponential specializes it.
* gaussian_fixed gives C(p)/n. fixed_refresh covers a larger class with
  independent noise in each conditional coordinate.
* transformed_large gives a weaker bound under fourth moments for
  measurable transformations of a latent Gaussian vector. The exact
  criterion for the sharper rate in this class is given in high_iff.

These results address subfamilies of WildCube.Theorem43Single. They do
not assert its unrestricted upper bound. The statistic and conditional
quantile are the ones from SelfNormalized.Experiments.
-/

/-! ## Adding independent Gaussian arrays -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Concentration
open Gaussian (arrayLaw)
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
abbrev Mat (p:ℕ) := Matrix (Fin p) (Fin p) ℝ
open ShiftedInversion (freq)
open SignedProjection (wave pair)

private theorem matrix_meas {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) : Measurable A.mulVec := by
  unfold Matrix.mulVec dotProduct;fun_prop

private theorem wave_id {p:ℕ} (t x:Fin p→ℝ) : wave t x=Complex.exp (((dotProduct t x:ℝ):ℂ)*Complex.I) := by
  change Complex.exp (((dotProduct x t:ℝ):ℂ)*Complex.I)=_
  rw [dotProduct_comm]

private theorem factor_wave {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (t:Fin p→ℝ) :
    (∫x,wave t (A.mulVec x) ∂freq p)=((exp (-(dotProduct t ((A*A.transpose).mulVec t))/2):ℝ):ℂ) := by
  simp_rw [wave_id,Matrix.dotProduct_mulVec]
  have h:= ShiftedInversion.gaussian_kernel_fourier (Matrix.vecMul t A)
  change (∫x,Complex.exp (((dotProduct (Matrix.vecMul t A) x:ℝ):ℂ)*Complex.I) ∂freq p) =
      ((exp (-(dotProduct (Matrix.vecMul t A) (Matrix.vecMul t A))/2):ℝ):ℂ) at h
  rw [h]
  congr 3
  rw [←Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose A t,Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

private theorem wave_add {p:ℕ} (t x y:Fin p→ℝ) : wave t (x+y)=wave t x*wave t y := by
  simp only [wave_id,dotProduct_add,Complex.ofReal_add,add_mul,Complex.exp_add]


def gaussSum (C D:Mat p) (x:Vec p × Vec p) := C.mulVec x.1 + D.mulVec x.2

theorem sum_law (A C D:Mat p) (h:A*Aᵀ=C*Cᵀ+D*Dᵀ) :
    MeasurePreserving (gaussSum C D) ((iidNormal p).prod (iidNormal p))
      ((iidNormal p).map A.mulVec) := by
  have mx:Measurable (gaussSum C D) :=
    ((matrix_meas C).comp measurable_fst).add ((matrix_meas D).comp measurable_snd)
  have cf (t:Vec p) : (∫x,wave t (A.mulVec x) ∂freq p)=
      (∫y,wave t (gaussSum C D y) ∂(freq p).prod (freq p)) := by
    simp only [gaussSum,wave_add]
    rw [integral_prod_mul (fun x=>wave t (C.mulVec x)) (fun x=>wave t (D.mulVec x)),
      factor_wave,factor_wave,factor_wave,←Complex.ofReal_mul,←exp_add]
    congr 2
    rw [h,Matrix.add_mulVec,dotProduct_add];ring
  refine ⟨mx,?_⟩
  ext S hs
  rw [Measure.map_apply mx hs, Measure.map_apply (matrix_meas A) hs]
  have H:=SignedProjection.projected_mass_unique (freq p) ((freq p).prod (freq p))
    (fun _=>1) (fun _=>1) A.mulVec (gaussSum C D) measurable_const measurable_const
    (integrable_const _) (integrable_const _) (matrix_meas A) mx (by simpa using cf) S hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Measure.real] using H.symm

theorem equal_gram (C:Mat p) (g:C*Cᵀ=1) :
    MeasurePreserving C.mulVec (iidNormal p) (iidNormal p) := by
  have m:=sum_law (1:Mat p) C 0 (by simp [g])
  have e:gaussSum C 0 = C.mulVec ∘ Prod.fst := by ext x; simp [gaussSum]
  rw [e,show (1:Mat p).mulVec=id from funext Matrix.one_mulVec,Measure.map_id] at m
  refine ⟨matrix_meas C,?_⟩
  have h:=m.map_eq
  rw [←Measure.map_map (matrix_meas C) measurable_fst,Measure.map_fst_prod] at h
  simpa using h

abbrev twins (μ:Measure (Rows n p)) := μ.prod μ
abbrev tw (n p:ℕ) := twins (arrayLaw n p)
def push (A:Mat p) (x:Rows n p) : Rows n p := transformedRows n A x

theorem push_m (A:Mat p) : Measurable (push (n:=n) A) := by
  unfold push transformedRows;exact measurable_pi_lambda _ fun i => (matrix_meas A).comp (measurable_pi_apply i)

theorem array_sum (A C D:Mat p) (h:A*Aᵀ=C*Cᵀ+D*Dᵀ) :
    MeasurePreserving (fun z:Rows n p × Rows n p=> push C z.1 + push D z.2)
      (tw n p) ((arrayLaw n p).map (push A)) := by
  let M:=Measure.pi (fun _:Fin n => (iidNormal p).map A.mulVec)
  have m:MeasurePreserving (push A) (arrayLaw n p) M :=
    measurePreserving_pi (fun _:Fin n => iidNormal p) (fun _=> (iidNormal p).map A.mulVec)
      (f:=fun _ => A.mulVec) (fun _=>⟨matrix_meas _,rfl⟩)
  rw [m.map_eq]
  let E:=MeasurableEquiv.arrowProdEquivProdArrow (Vec p) (Vec p) (Fin n)
  have l:=measurePreserving_arrowProdEquivProdArrow (Vec p) (Vec p)
    (Fin n) (fun _=>iidNormal p) (fun _=>iidNormal p)
  have q:=measurePreserving_pi (fun _:Fin n=> (iidNormal p).prod (iidNormal p))
    (fun _=> (iidNormal p).map A.mulVec) (f:=fun _=>gaussSum C D) (fun _=>sum_law A C D h)
  exact q.comp (MeasurePreserving.symm E l)

end SelfNormalized.WildCube.Dense
end
end

/-! ## Rotation in the space of two samples -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

def spin {E:Type*} [AddCommGroup E] [Module ℝ E] (r:ℝ) (w:E×E) : E×E :=
  (cos r • w.1 + sin r • w.2, (-sin r) • w.1 + cos r • w.2)

theorem spin_one (r:ℝ) : MeasurePreserving (spin r)
    (normalRef.prod normalRef) (normalRef.prod normalRef) := by
  let A: Mat 2:=!![cos r, sin r; -sin r, cos r]
  have g:A*Aᵀ=1:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq r]
  let e:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℝ)
  have eq:MeasurePreserving e (iidNormal 2) (normalRef.prod normalRef) :=
    measurePreserving_piFinTwo (fun _:Fin 2=>normalRef)
  have id : spin (E:=ℝ) r = e ∘ (A.mulVec ∘ e.symm) := by
    ext w <;> simp [spin,e,A,MeasurableEquiv.piFinTwo_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [id]
  exact eq.comp ((equal_gram A g).comp (MeasurePreserving.symm e eq))

theorem spin_pi {E:Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (q:ℕ) (μ:Measure E) [IsProbabilityMeasure μ] (r:ℝ)
    (law:MeasurePreserving (spin r) (μ.prod μ) (μ.prod μ)) :
    let M:=Measure.pi (fun _:Fin q=>μ)
    MeasurePreserving (spin r) (M.prod M) (M.prod M) := by
  let e:=MeasurableEquiv.arrowProdEquivProdArrow E E (Fin q)
  have eq:=measurePreserving_arrowProdEquivProdArrow E E (Fin q) (fun _=>μ) (fun _=>μ)
  have g:=measurePreserving_pi (fun _:Fin q=>μ.prod μ) (fun _=>μ.prod μ)
    (f:=fun _=>spin r) (fun _=>law)
  exact eq.comp (g.comp (MeasurePreserving.symm e eq))

theorem spin_array (n p:ℕ) (r:ℝ) : MeasurePreserving (spin r) (tw n p) (tw n p) :=
  spin_pi n (iidNormal p) r (spin_pi p normalRef r (spin_one r))

theorem push_add (A:Mat p) (x y:Rows n p) : push A (x+y)=push A x+push A y := by
  funext i;exact Matrix.mulVec_add A (x i) (y i)

theorem push_smul (A:Mat p) (s:ℝ) (x:Rows n p) : push A (s • x)=s • push A x := by
  funext i;exact Matrix.mulVec_smul A s (x i)

theorem spin_sample {P:RowLaw p} {A:Mat p} (rep:Representation P A) (n:ℕ) (r:ℝ) :
    MeasurePreserving (spin r) (twins (sample P n)) (twins (sample P n)) := by
  have m : MeasurePreserving (push A) (arrayLaw n p) (sample P n):=rep.map n
  have z:=m.prod m
  have c : spin (E:=Rows n p) r ∘ Prod.map (push A) (push A) =
      Prod.map (push A) (push A) ∘ spin r := by
    funext w
    simp only [Function.comp_apply,Prod.map_apply,spin,push_add,push_smul]
    rfl
  have ms : Measurable (spin (E:=Rows n p) r) := (spin_array n p r).measurable
  refine ⟨ms,?_⟩
  change ((sample P n).prod (sample P n)).map _=_
  rw [←z.map_eq,Measure.map_map ms z.measurable,c,←Measure.map_map z.measurable
    (spin_array n p r).measurable]
  exact (congrArg (fun μ=>Measure.map (Prod.map (push A) (push A)) μ) (spin_array n p r).map_eq).trans z.map_eq

theorem spin_add {E:Type*} [AddCommGroup E] [Module ℝ E] (a b:ℝ) (w:E×E) :
    (spin (a+b) w).1 = cos b • (spin a w).1 + sin b • (spin a w).2 := by
  simp only [spin,Real.cos_add,Real.sin_add,smul_add,smul_smul,←add_assoc]
  module

end SelfNormalized.WildCube.Dense
end
end

/-! ## The spectral decomposition for a short rotation -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

theorem form {P:RowLaw p} {A:Mat p} (rep:Representation P A) (sp:spectralBounds P κ K) (x:Vec p) :
    κ*(∑ i,x i ^ 2) ≤ dotProduct x ((A*Aᵀ).mulVec x) ∧
    dotProduct x ((A*Aᵀ).mulVec x) ≤ K*(∑ i,x i ^ 2) := by
  have eq:dotProduct x ((A*Aᵀ).mulVec x) = (∑i,∑j,x i*correl P i j*x j) := by
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct,Matrix.mul_apply, Matrix.transpose_apply,rep.gram,
      Finset.mul_sum,mul_assoc]
  rw [eq];exact sp x

theorem gram_scale (A:Mat p) (c:ℝ) :
    (c • A)*(c • A)ᵀ = c^2 • (A*Aᵀ) := by
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

def diag (p:ℕ) (r:ℝ) : Mat p := Matrix.diagonal (fun _=>r)
theorem gram_diag (p:ℕ) (c:ℝ) :
    (c • (1:Mat p))*(c • (1:Mat p))ᵀ=diag p (c^2) := by
  rw [gram_scale]
  ext i j
  by_cases w:i=j <;>simp [diag,w,Matrix.one_apply]

theorem complement (A:Mat p) (s:ℝ)
    (hi:∀x:Vec p, dotProduct x ((A*Aᵀ).mulVec x) ≤ K*(∑ i,x i ^ 2))
    (small:s^2*K≤κ) : ∃D:Mat p,D*Dᵀ+(s • A)*(s • A)ᵀ=diag p κ := by
  let R:=A*Aᵀ
  let U:=diag p κ
  have ps:(U-s^2 • R).PosSemidef := by
    constructor
    · change (U-s^2 • R).conjTranspose=U-s^2 • R
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [R,U,diag,Matrix.transpose_sub,Matrix.transpose_mul]
    · intro x
      have d:U.mulVec x=κ • x:=by funext i;simp [U,diag,Matrix.mulVec_diagonal]
      have starid:star x=x:=star_trivial x
      have scale:(s^2 • R).mulVec x = s^2 • R.mulVec x := by
        funext i; simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
      rw [starid, Matrix.sub_mulVec,d,scale,dotProduct_sub,dotProduct_smul,
        dotProduct_smul,smul_eq_mul,smul_eq_mul]
      have e:dotProduct x x=∑i,(x i)^2:=by simp [dotProduct,pow_two]
      rw [e];apply sub_nonneg.mpr
      have nn:0≤∑i,x i^2:=by positivity
      exact (mul_le_mul_of_nonneg_left (hi x) (sq_nonneg s)).trans
        (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right small nn)
  let D:=ps.sqrt
  have sym:Dᵀ=D:=by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial];exact ps.posSemidef_sqrt.1
  have ss:D*D=U-s^2 • R:=ps.sqrt_mul_self
  exact ⟨D,by rw [sym,ss,gram_scale];exact sub_add_cancel ..⟩

theorem half_factors {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (r:ℝ) (small:(sin r)^2*K ≤ κ) :
    ∃ C D:Mat p, (cos r • A)*(cos r • A)ᵀ = C*Cᵀ+D*Dᵀ ∧
      ∀u:ℝ, u^2=(sin r)^2 →
      (sqrt κ • (1:Mat p))*(sqrt κ • (1:Mat p))ᵀ = D*Dᵀ + (u • A)*(u • A)ᵀ := by
  obtain ⟨C,c⟩:=GrowingGaussian.exists_residual_factor A (κ:=κ) (fun x=>(form rep sp x).1)
  obtain ⟨D,d⟩:=complement A (sin r) (fun x=>(form rep sp x).2) small
  refine ⟨C,D,?_,?_⟩
  · change A*Aᵀ=C*Cᵀ+diag p κ at c
    rw [←d,←add_assoc,gram_scale] at c
    rw [gram_scale,show (cos r)^2 = 1-(sin r)^2 by linarith [Real.sin_sq_add_cos_sq r],
      sub_smul,one_smul]
    exact sub_eq_of_eq_add c
  · intro u hu
    rw [gram_diag,sq_sqrt kp.le,gram_scale,hu,←gram_scale]
    exact d.symm

end SelfNormalized.WildCube.Dense
end
end

/-! ## Coordinatewise maps and deletion of a column -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}


theorem identity_load (p:ℕ) : Load (1:Mat p) 1 1 := by
  refine ⟨zero_le_one,zero_le_one,?_,?_⟩
  · intro j
    simp [Matrix.one_apply]
  · intro i
    simp [Matrix.one_apply]

def shiftCols (x:Rows n p) (s:ℝ) (z:Fin p → Vec n) : Rows n p :=
  x+s • (fun i j=>z j i)


structure Transform (p:ℕ) where
  g : Fin p → ℝ → ℝ
  meas : ∀ j, Measurable (g j)

namespace Transform
variable (F:Transform p)
def row (z:Vec p) : Vec p := fun j=>F.g j (z j)
def map (z:Rows n p) : Rows n p := fun i j=>F.g j (z i j)
theorem maps : Measurable (F.map (n:=n)) := measurable_pi_lambda _ fun i=>
  measurable_pi_lambda _ fun j=>(F.meas j).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
theorem sample_law {P Q:RowLaw p} (h:MeasurePreserving F.row (P:Measure (Vec p))
    (Q:Measure (Vec p))) (n:ℕ) : MeasurePreserving F.map (sample P n) (sample Q n) :=
  measurePreserving_pi _ _ (fun _=>h)
theorem shift_skip (ν:ProbabilityMeasure ℝ) (x:Rows n p) (s t:ℝ) (i:Fin p)
    (z y:Fin p → Vec n) (h:∀ j, j≠i → z j=y j) :
    skipCDF 1 ν t i (F.map (shiftCols x s z))=skipCDF 1 ν t i (F.map (shiftCols x s y)) := by
  have eq (j:Fin p) (e:(1:Mat p) j i=0) :
      (fun k=>F.map (shiftCols x s z) k j)=(fun k=>F.map (shiftCols x s y) k j) := by
    have ji : j≠i:=by intro a;subst j;simp at e
    funext k
    simp [Transform.map,shiftCols,h j ji]
  unfold skipCDF
  congr 1
  ext w
  simp only [avoid,mem_setOf_eq]
  exact ⟨fun a j e=>(eq j e) ▸ a j e,fun a j e=>(eq j e).symm ▸ a j e⟩

variable [NeZero p]

theorem shift_control (h:matching ν B) (tp:0≤t) (x:Rows n p) (s:ℝ) :
    let f := fun z=>wildCDF ν t (F.map (shiftCols x s z))
    let g := fun i z=>skipCDF 1 ν t i (F.map (shiftCols x s z))
    Control f g (price B t) 1 := by
  have m:=F.maps.comp (show Measurable (shiftCols x s) by unfold shiftCols;fun_prop)
  have load:=identity_load p
  refine ⟨(wildCDF_measurable ν t).comp m,fun _=>wildCDF_mem ν t _,
    fun i=>(skip_m 1 i t ν).comp m,fun _ _=>⟨measureReal_nonneg,measureReal_le_one⟩,
    ?_,fun z=>skip_total load ν t _,fun i z y a=>shift_skip F ν x s t i z y a⟩
  intro i z
  simpa only [one_mul] using skip_bound h load i tp (F.map (shiftCols x s z))

/-- The noise is independent across columns. The shift is arbitrary. -/
theorem shift_variance (h:matching ν B) (tp:0≤t) (x:Rows n p) (s:ℝ) :
    let f:=fun z:Rows n p=>wildCDF ν t (F.map (x+s • z))
    (∫z,(f z-(∫y,f y ∂arrayLaw n p))^2 ∂arrayLaw n p) ≤ price B t := by
  intro f
  have m:Measurable f:=(wildCDF_measurable ν t).comp (F.maps.comp (by fun_prop:Measurable (fun z=>x+s • z)))
  let μ:=vecLaw (iidNormal n) p
  let flip:=fun z:Fin p→Vec n=> fun i j=>z j i
  have law:MeasurePreserving flip μ (arrayLaw n p):=sample_transpose p n
  have id : (∫z,f z ∂arrayLaw n p)=(∫z,f (flip z) ∂μ) := by
    rw [←law.map_eq,integral_map law.measurable.aemeasurable m.aestronglyMeasurable]
  rw [id,←law.map_eq,integral_map law.measurable.aemeasurable
    ((m.sub_const _).pow_const 2).aestronglyMeasurable]
  simpa only [mul_one] using control_variance (iidNormal n) (shift_control F h tp x s)
    (by unfold price;positivity)


end Transform
end SelfNormalized.WildCube.Dense
end
end

/-! ## Shared Gaussian noise -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}


theorem push_matrix (u:ℝ) (A:Mat p) (x:Rows n p) :
    push (u • A) x=u • push A x := by
  ext i j
  simp [push,transformedRows,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem push_identity (u:ℝ) (x:Rows n p) :
    push (u • (1:Mat p)) x = u • x := by
  rw [push_matrix];congr 1;funext i;exact Matrix.one_mulVec _

def comb (A D:Mat p) (u:ℝ) (w:Rows n p × Rows n p) :=
  push D w.1 + u • push A w.2
theorem comb_m (A D:Mat p) (u:ℝ) : Measurable (comb (n:=n) A D u) :=
  ((push_m _).comp measurable_fst).add (measurable_const.smul ((push_m _).comp measurable_snd))

theorem comb_law (n:ℕ) (A D:Mat p) (s u:ℝ)
    (h:(s • (1:Mat p))*(s • (1:Mat p))ᵀ = D*Dᵀ+(u • A)*(u • A)ᵀ) :
    MeasurePreserving (comb A D u) (tw n p) ((arrayLaw n p).map (fun z=>s • z)) := by
  have a:= array_sum (n:=n) _ _ _ h
  have e: push (n:=n) (s • (1:Mat p)) = (fun z=>s • z) := funext (push_identity _)
  rw [e] at a
  simp_rw [push_matrix] at a
  exact a

variable [NeZero p]

def delta (ν:ProbabilityMeasure ℝ) (t:ℝ) (x y:Rows n p) :=
  (wildCDF ν t x-wildCDF ν t y)^2

theorem delta_m {Z:Type*} [MeasurableSpace Z] {a d:Z→Rows n p}
    (ma:Measurable a) (md:Measurable d) : Measurable (fun z=>delta ν t (a z) (d z)) :=
  (((wildCDF_measurable ν t).comp ma).sub ((wildCDF_measurable ν t).comp md)).pow_const 2

theorem delta_i {Z:Type*} [MeasurableSpace Z] {μ:Measure Z} [IsProbabilityMeasure μ]
    {a d:Z→Rows n p} (ma:Measurable a) (md:Measurable d) :
    Integrable (fun z=>delta ν t (a z) (d z)) μ := by
  apply good_int _ (delta_m ma md)
  intro z
  have l:=wildCDF_mem ν t (a z)
  have r:=wildCDF_mem ν t (d z)
  exact ⟨sq_nonneg _,(sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
    ⟨by linarith [l.1,r.2],by linarith [l.2,r.1]⟩)⟩


namespace Transform
variable (G:Transform p)
def dist (ν:ProbabilityMeasure ℝ) (t:ℝ) (x y:Rows n p) :=
  delta ν t (G.map x) (G.map y)
theorem dist_m {Z:Type*} [MeasurableSpace Z] {a d:Z→Rows n p}
    (ma:Measurable a) (md:Measurable d) : Measurable (fun z=>dist G ν t (a z) (d z)) :=
  delta_m (G.maps.comp ma) (G.maps.comp md)
theorem dist_i {Z:Type*} [MeasurableSpace Z] {μ:Measure Z} [IsProbabilityMeasure μ]
    {a d:Z→Rows n p} (ma:Measurable a) (md:Measurable d) :
    Integrable (fun z=>dist G ν t (a z) (d z)) μ :=
  delta_i (G.maps.comp ma) (G.maps.comp md)
theorem shared_noise (h:matching ν B) (tp:0≤t) (x:Rows n p)
    (A D:Mat p) (s u:ℝ)
    (law:∀v:ℝ,v^2=u^2 → (s • (1:Mat p))*(s • (1:Mat p))ᵀ =
        D*Dᵀ+(v • A)*(v • A)ᵀ) :
    (∫w,dist G ν t (x+comb A D (-u) w) (x+comb A D u w) ∂tw n p) ≤
      4*price B t := by
  let f:=fun z:Rows n p=>wildCDF ν t (G.map (x+z))
  let m:=∫z,f (s • z) ∂arrayLaw n p
  let r:=fun z:Rows n p=>(f z-m)^2
  have rm:Measurable r:=(((wildCDF_measurable ν t).comp (G.maps.comp (measurable_const.add measurable_id))).sub_const _).pow_const 2
  have q (v:ℝ) (e:v^2=u^2) :
      Integrable (fun w=>r (comb A D v w)) (tw n p) ∧
      (∫w,r (comb A D v w) ∂tw n p) ≤ price B t := by
    have l:=comb_law n A D s v (law v e)
    constructor
    · have g:Measurable (fun w=>x+comb A D v w):=measurable_const.add (comb_m ..)
      letI:=isProbabilityMeasure_map (μ:=tw n p) (G.maps.comp g).aemeasurable
      exact Integrable.comp_measurable
        (errSq_integrable ((tw n p).map (G.map ∘ (fun w=>x+comb A D v w))) ν t m) (G.maps.comp g)
    · rw [←integral_map l.measurable.aemeasurable rm.aestronglyMeasurable,l.map_eq,
        integral_map (show Measurable (fun z:Rows n p=>s • z) by fun_prop).aemeasurable rm.aestronglyMeasurable]
      exact shift_variance G h tp x s
  have a:=q (-u) (by ring)
  have b:=q u rfl
  have est (w:Rows n p × Rows n p) :
      dist G ν t (x+comb A D (-u) w) (x+comb A D u w) ≤
      2*r (comb A D (-u) w) + 2*r (comb A D u w) := by
    change (f _-f _)^2 ≤ _
    unfold r
    nlinarith only [sq_nonneg (f (comb A D (-u) w)+f (comb A D u w)-2*m)]
  apply (integral_mono
    (dist_i G (measurable_const.add (comb_m ..)) (measurable_const.add (comb_m ..)))
    ((a.1.const_mul (2:ℝ)).add (b.1.const_mul (2:ℝ))) est).trans
  simp only [Pi.add_apply]
  rw [integral_add (a.1.const_mul _) (b.1.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [a.2,b.2]


end Transform
end SelfNormalized.WildCube.Dense
end
end

/-! ## A path between independent samples -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}


theorem mid_law {P:RowLaw p} {A C D:Mat p} (rep:Representation P A)
    (n:ℕ) (c:ℝ) (h:(c • A)*(c • A)ᵀ = C*Cᵀ+D*Dᵀ) :
    MeasurePreserving (fun z:Rows n p × Rows n p=>push C z.1+push D z.2)
      (tw n p) ((sample P n).map (fun x=>c • x)) := by
  have a:= array_sum (n:=n) _ _ _ h
  have e : push (n:=n) (c • A)=(fun x:Rows n p=>c • x) ∘ push A := funext (push_matrix _ _)
  have m : MeasurePreserving (push A) (arrayLaw n p) (sample P n):=rep.map n
  rw [e,←Measure.map_map (show Measurable (fun x:Rows n p=>c • x) by fun_prop)
    m.measurable,m.map_eq] at a
  exact a

theorem transport {Z W E:Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace E]
    {μ:Measure Z} {ξ:Measure W} {N:Measure E} {a:Z→E} {b:W→E}
    (m:MeasurePreserving a μ N) (q:MeasurePreserving b ξ N) {f:E→ℝ}
    (mf:Measurable f) : (∫x,f (a x) ∂μ)=(∫x,f (b x) ∂ξ) := by
  rw [←integral_map m.measurable.aemeasurable mf.aestronglyMeasurable,
    ←integral_map q.measurable.aemeasurable mf.aestronglyMeasurable,m.map_eq,q.map_eq]

variable [NeZero p]

namespace Transform
variable (G:Transform p)
theorem midpoint {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (n:ℕ)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,dist G ν t (cos r • w.1+(-sin r) • w.2) (cos r • w.1+sin r • w.2)
      ∂twins (sample P n)) ≤ 4*price B t := by
  let μ:=arrayLaw n p
  let Q:=sample P n
  let c:=cos r
  let s:=sin r
  obtain ⟨C,D,mid,law⟩:=half_factors rep sp kp r small
  let F := fun w:Rows n p × Rows n p => dist G ν t (w.1 + (-s) • w.2) (w.1+s • w.2)
  have fm : Measurable F := dist_m G (by fun_prop) (by fun_prop)
  let T:=fun x:Rows n p => c • x
  have tt : MeasurePreserving T Q (Q.map T):= ⟨by unfold T;fun_prop,rfl⟩
  have source:=tt.prod (MeasurePreserving.id Q)
  have target:=((mid_law rep n c mid).prod (rep.map n)).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ μ μ))
  let L := fun w:Rows n p × (Rows n p × Rows n p)=>push C w.1+comb A D (-s) w.2
  let R := fun w:Rows n p × (Rows n p × Rows n p)=>push C w.1+comb A D s w.2
  let H := fun w => dist G ν t (L w) (R w)
  have ih: Integrable H (μ.prod (tw n p)) := dist_i G
    (((push_m _).comp measurable_fst).add ((comb_m ..).comp measurable_snd))
    (((push_m _).comp measurable_fst).add ((comb_m ..).comp measurable_snd))
  change (∫w, F (Prod.map T id w) ∂Q.prod Q) ≤ _
  rw [transport source target fm]
  have idh : (fun w=>F ((Prod.map (fun z:Rows n p × Rows n p=>push C z.1+push D z.2)
      (transformedRows n A) ∘ MeasurableEquiv.prodAssoc.symm) w))=H := by
    funext w
    change dist G ν t (push C w.1+push D w.2.1+(-s) • push A w.2.2)
      (push C w.1+push D w.2.1+s • push A w.2.2) = _
    rw [add_assoc,add_assoc]
    rfl
  rw [idh,integral_prod H ih]
  apply (integral_mono ih.integral_prod_left (integrable_const (4*price B t))
    (fun z=>shared_noise G h tp (push C z) A D (sqrt κ) s law)).trans
  simp

def path (r:ℝ) (w:Rows n p × Rows n p) := (spin r w).1

theorem path_m (n p:ℕ) (r:ℝ) : Measurable (path (n:=n) (p:=p) r) :=
  measurable_fst.comp (spin_array n p r).measurable

theorem step {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (n:ℕ)
    (a r:ℝ) (small:(sin r)^2*K ≤ κ) :
    (∫w,dist G ν t (path a w) (path (a+2*r) w) ∂twins (sample P n)) ≤ 4*price B t := by
  let F:=fun w:Rows n p × Rows n p=>
    dist G ν t (cos r • w.1+(-sin r) • w.2) (cos r • w.1+sin r • w.2)
  have fm:Measurable F:=dist_m G (by fun_prop) (by fun_prop)
  have v (w:Rows n p × Rows n p) : dist G ν t (path a w) (path (a+2*r) w) =
      F (spin (a+r) w) := by
    have u:=spin_add (a+r) (-r) w
    rw [add_neg_cancel_right,Real.cos_neg,Real.sin_neg] at u
    have l:=spin_add (a+r) r w
    rw [show a+r+r=a+2*r by ring] at l
    unfold path F
    rw [u,l]
  simp_rw [v]
  have m:=spin_sample rep n (a+r)
  rw [←integral_map m.measurable.aemeasurable fm.aestronglyMeasurable,m.map_eq]
  exact midpoint G rep sp kp h tp n r small

omit [NeZero p] in
theorem chain (g:ℕ→ℝ) (m:ℕ) :
    (g 0-g m)^2 ≤ m*∑i∈Finset.range m,(g i-g (i+1))^2 := by
  have e : g 0-g m=∑ i∈Finset.range m,(g i-g (i+1)) :=
    (Finset.sum_range_sub' g m).symm
  rw [e]
  have u:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _=>(1:ℝ)) (fun i=>g i-g (i+1))
  simpa using u

theorem chain_bound {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (h:matching ν B) (tp:0≤t) (n m:ℕ)
    (r:ℝ) (small:(sin r)^2*K ≤ κ) (last:(m:ℝ)*(2*r)=π/2) :
    (∫w,dist G ν t w.1 w.2 ∂twins (sample P n)) ≤ (4*(m:ℝ)^2)*price B t := by
  let μ:=twins (sample P n)
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure μ:=Measure.prod.instIsProbabilityMeasure _ _
  let θ:=fun i:ℕ=>(i:ℝ)*(2*r)
  let E:=fun i:ℕ=>fun w:Rows n p × Rows n p=>dist G ν t (path (θ i) w) (path (θ (i+1)) w)
  have ie(i:ℕ):Integrable (E i) μ:=dist_i G (path_m ..) (path_m ..)
  have ub(i:ℕ):(∫ w,E i w ∂μ)≤4*price B t := by
    have id:θ (i+1)=θ i+2*r:=by unfold θ;push_cast;ring
    unfold E;rw [id];exact step G rep sp kp h tp n _ r small
  have d(w:Rows n p × Rows n p) : dist G ν t w.1 w.2 ≤ (m:ℝ)*∑i∈Finset.range m,E i w := by
    have z : path (θ 0) w=w.1:=by simp [path,θ,spin]
    have u : path (θ m) w=w.2:=by simp [path,show θ m=π/2 from last,spin]
    have q:=chain (fun i=>wildCDF ν t (G.map (path (θ i) w))) m
    rw [z,u] at q
    exact q
  apply (integral_mono (dist_i G measurable_fst measurable_snd)
    ((integrable_finset_sum (Finset.range m) (fun i _=>ie i)).const_mul (m:ℝ)) d).trans
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>ie i)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range m)
    (fun i _=>ub i)) (Nat.cast_nonneg (α:=ℝ) m)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];exact le_of_eq (by ring)


end Transform
end SelfNormalized.WildCube.Dense
end
end

/-! ## Variance under dense dependence -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}


theorem steps (kp:0<κ) (Ku:κ≤K) :
    ∃ (m:ℕ) (r:ℝ), 1≤m ∧ (sin r)^2*K ≤ κ ∧ (m:ℝ)*(2*r)=π/2 ∧
      (m:ℝ) ≤ 1+π/4*sqrt (K/κ) := by
  have k:=kp.trans_le Ku
  let z:=π/4*sqrt (K/κ)
  let m:=⌈z⌉₊
  have zp:0<z:=by unfold z;positivity
  have m0:0<m:=Nat.ceil_pos.mpr zp
  have mp:0<(m:ℝ):=by exact_mod_cast m0
  let r:=π/(4*m)
  refine ⟨m,r,m0,?_,by unfold r;field_simp;ring,?_⟩
  · have low:z≤(m:ℝ):=Nat.le_ceil _
    have bd:r*sqrt (K/κ) ≤ 1:=by
      unfold r;rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      unfold z at low;linarith
    have ss:=pow_le_pow_left₀ (show 0≤r*sqrt (K/κ) by unfold r;positivity) bd 2
    rw [mul_pow,sq_sqrt (by positivity),←mul_div_assoc,one_pow,div_le_iff₀ kp,one_mul] at ss
    exact (mul_le_mul_of_nonneg_right (Real.sin_sq_le_sq (x:=r)) k.le).trans ss
  · change (⌈z⌉₊:ℝ)≤1+z
    linarith only [Nat.ceil_lt_add_one zp.le]

def multiplierCost (κ K:ℝ) := 4*(1+π/4*sqrt (K/κ))^2
theorem multiplierCost_pos (κ K:ℝ) : 0<multiplierCost κ K := by
  unfold multiplierCost;positivity

variable [NeZero p]

theorem independent_copy (P:RowLaw p) (n:ℕ) (ν:ProbabilityMeasure ℝ) (t:ℝ) :
    (∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤
    (∫w,delta ν t w.1 w.2 ∂twins (sample P n)) := by
  let μ:=sample P n
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let F:=fun w:Rows n p × Rows n p=> delta ν t w.1 w.2
  have fi : Integrable F (μ.prod μ):=delta_i measurable_fst measurable_snd
  let V:=∫x,errSq ν t (meanCDF ν n P t) x ∂μ
  have step (y:Rows n p) : V≤∫x,F (x,y) ∂μ := by
    change V ≤ ∫x,errSq ν t (wildCDF ν t y) x ∂sample P n
    rw [centering_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  change V ≤ ∫w,F w ∂μ.prod μ
  rw [integral_prod_symm _ fi]
  exact le_trans (by simp : V ≤ ∫_y:Rows n p,V ∂μ)
    (integral_mono (integrable_const _) fi.integral_prod_right step)

/-- Dense Gaussian dependence incurs a factor controlled by the two spectral bounds.
The sample scatter need not be invertible. -/
theorem transform_variance {P Q:RowLaw p} (G:Transform p)
    (law:MeasurePreserving G.row (P:Measure (Vec p)) (Q:Measure (Vec p))) {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (Ku:κ≤K)
    (h:matching ν B) (tp:0≤t) (n:ℕ) :
    (∫x,errSq ν t (meanCDF ν n Q t) x ∂sample Q n) ≤ multiplierCost κ K*price B t := by
  obtain ⟨m,r,_,small,last,cap⟩:=steps kp Ku
  apply (independent_copy Q n ν t).trans
  have g:=G.sample_law law n
  have gg:MeasurePreserving (Prod.map G.map G.map) (twins (sample P n)) (twins (sample Q n)):=g.prod g
  rw [←gg.map_eq,integral_map gg.measurable.aemeasurable
    (delta_m measurable_fst measurable_snd).aestronglyMeasurable]
  apply (G.chain_bound rep sp kp h tp n m r small last).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) (by norm_num))
    (by unfold price;positivity)


/-- Dense Gaussian dependence incurs a factor controlled by the two spectral bounds.
The sample scatter need not be invertible. -/
theorem dense_variance {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (sp:spectralBounds P κ K) (kp:0<κ) (Ku:κ≤K)
    (h:matching ν B) (tp:0≤t) (n:ℕ) :
    (∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ multiplierCost κ K*price B t := by
  exact transform_variance (P:=P) ⟨fun _=>id,fun _=>measurable_id⟩
    (MeasurePreserving.id _) rep sp kp Ku h tp n

end SelfNormalized.WildCube.Dense
end
end

/-! ## Measurable transformations of Gaussian rows -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
variable {l u β M b ρ : ℝ}
/-- Measurable coordinatewise transformations of a latent Gaussian row.
The latent spectrum is separated from the spectrum of the observed row. -/
def Latent (P:RowLaw p) (l u:ℝ) : Prop :=
  ∃ (Q:RowLaw p) (A:Mat p) (G:Transform p),
    Representation Q A ∧ spectralBounds Q l u ∧ 0<l ∧ l≤u ∧
    MeasurePreserving G.row (Q:Measure (Vec p)) (P:Measure (Vec p))

theorem latent_variance [NeZero p] {P:RowLaw p}
    (h:matching ν B) (gen:Latent P l u) (tp:0≤t) (n:ℕ) :
    (∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n) ≤ multiplierCost l u*price B t := by
  obtain ⟨Q,A,G,rep,spec,lp,lu,law⟩:=gen
  exact transform_variance G law rep spec lp lu h tp n

theorem transformed_rate (l u:ℝ) (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (e : ℝ),
      Data S M κ K b ρ n P → (∀ i j, (∑ l, A i l*A j l) = correl P i j) →
      Latent P l u → √(relaxed n p) ≤ e → (decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep := h.eta_pos
  have hp := half_pos ep
  have kp := h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨H,T,hp',_,mse⟩ := actual_mse h
  let L := multiplierCost l u*scaleFactor K B (η/2)
  have lp : 0 < L := by exact mul_pos (multiplierCost_pos ..) (by unfold scaleFactor;positivity)
  let J := √H
  have jp : 0 < J := sqrt_pos.mpr hp'
  refine ⟨C+1+(J+1)+2*L+2*(J+1)/η,max S T,by positivity,lt_of_lt_of_le sp (le_max_left ..),?_⟩
  intro n p _ _ P A e data fac gen re dim
  have rp := relaxed_pos n p
  have epos := (sqrt_pos.mpr rp).trans_le re
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  apply centered_transfer P A ep h.eta_lt (show 0 < C+1 by positivity) jp lp epos data.std fac
  · intro t
    by_cases small : relaxed n p ≤ 1
    · have s : relaxed n p ≤ √(relaxed n p) := by
        apply le_sqrt_of_sq_le
        nlinarith only [rp,small]
      exact (pop n p P A (data.restrict (le_max_left ..)) fac t).trans
        (mul_le_mul (by linarith) (s.trans re) rp.le (by positivity))
    · have one : 1 ≤ e := (Real.one_le_sqrt.mpr (le_of_not_ge small)).trans re
      have mass : rectangleMass P n (cube t) ∈ Icc (0:ℝ) 1 :=
        ⟨measureReal_nonneg,measureReal_le_one⟩
      have rg := curve_range A t
      have bd : |rectangleMass P n (cube t) - curve A t| ≤ 1 :=
        abs_le.mpr ⟨by linarith [mass.1,rg.2],by linarith [mass.2,rg.1]⟩
      exact bd.trans (one.trans (le_mul_of_one_le_left epos.le (by linarith)))
  · intro t ct
    have u := mse n p P A (data.restrict (le_max_right ..)) fac t ct
    rw [centering_identity] at u
    have z : 0 ≤ ∫ x, errSq ν t (meanCDF ν n P t) x ∂sample P n :=
      integral_nonneg (fun x => sq_nonneg _)
    have sm : (meanCDF ν n P t - curve A t)^2 ≤ H*relaxed n p :=
      (le_add_of_nonneg_left z).trans u
    apply le_trans _ (mul_le_mul_of_nonneg_left re jp.le)
    unfold J
    rw [←sqrt_mul hp'.le,←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt sm
  · intro t ct
    apply (latent_variance h.weights gen (radius_nonneg hp ct) n).trans
    have z := price_decay data fac kp hp ct (B:=B)
    rw [show L=multiplierCost l u*scaleFactor K B (η/2) from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left dim
      (by unfold scaleFactor;positivity))) (multiplierCost_pos ..).le

end SelfNormalized.WildCube.Dense
end
end

/-! ## High dimensions and the signed mean difference -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open Replica EmpiricalCube
variable {β M b ρ:ℝ}
theorem dimension_decay [NeZero n] [NeZero p] (grow:3*log n ≤ slope B*log p) :
    (decay B p)^2 ≤ (1/(n:ℝ))^3 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [decay,sq,←exp_add,one_div,←exp_log np,←exp_neg,←exp_nat_mul]
  apply exp_le_exp.mpr
  unfold exponent
  norm_num
  linarith only [grow]

theorem centering_reduction (l u:ℝ) (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (e : ℝ),
      Data S M κ K b ρ n P → (∀i j,(∑ k,A i k*A j k)=correl P i j) → Latent P l u →
      (∀t,curve A t ∈ Icc (η/2) (1-η/2) → |meanCDF ν n P t - rawMean ν P n t| ≤ e) →
      relaxed n p ≤ e → (decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep := h.eta_pos
  have hp := half_pos ep
  have kp := h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨J,T,jp,_,raw⟩ := before_centering h
  let L := multiplierCost l u*scaleFactor K B (η/2)
  have lp : 0 < L := by exact mul_pos (multiplierCost_pos ..) (by unfold scaleFactor;positivity)
  let W := C + (J+1+1) + 2*L
  have wp : 0 < W := by unfold W; positivity
  refine ⟨W + 2*(J+1+1)/η,max S T,by positivity,lt_of_lt_of_le sp (le_max_left ..),?_⟩
  intro n p _ _ P A e data fac gen shift re dim
  have epos := (relaxed_pos n p).trans_le re
  apply centered_transfer P A ep h.eta_lt cp (show 0<J+1 by positivity) lp epos data.std fac
  · intro t
    exact (pop n p P A (data.restrict (le_max_left ..)) fac t).trans
      (mul_le_mul_of_nonneg_left re cp.le)
  · intro t ct
    apply (abs_sub_le _ (rawMean ν P n t) _).trans
    have z:= (raw n p P A (data.restrict (le_max_right ..)) fac t).1.trans
      (mul_le_mul_of_nonneg_left re jp.le)
    exact (add_le_add (shift t ct) z).trans_eq (by ring)
  · intro t ct
    apply (latent_variance h.weights gen (radius_nonneg hp ct) n).trans
    have z := price_decay data fac kp hp ct (B:=B)
    rw [show L=multiplierCost l u*scaleFactor K B (η/2) from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left dim
      (by unfold scaleFactor;positivity))) (multiplierCost_pos ..).le


/-- The lower dimension threshold pays for both cutoff crossings.
This conclusion needs no centering estimate in addition to Data and Latent. -/
theorem transformed_large (l u:ℝ) (h:Parameters ν B η β M κ K b ρ) :
    ∃ C S:ℝ, 0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
      3*log n ≤ slope B*log p → ∀ P:RowLaw p,
      Data S M κ K b ρ n P → Latent P l u →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C * √(relaxed n p) := by
  obtain ⟨C,S,cp,sp,H⟩:=transformed_rate l u h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ grow P d g
  obtain ⟨A,fac⟩ := Manuscript.exists_gaussian_factor P h.lower.le d.spectrum
  apply H n p P A _ d fac g le_rfl
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have le:1/(n:ℝ) ≤ √(relaxed n p) := by
    apply le_sqrt_of_sq_le
    have a:1/(n:ℝ)≤1:=one_div_le_one_div_of_le zero_lt_one np |>.trans_eq (by norm_num)
    exact (pow_le_of_le_one (by positivity) a (by decide : (2:ℕ)≠0)).trans
      (relaxed_floor (NeZero.pos n) (NeZero.pos p))
  exact (dimension_decay grow).trans (pow_le_pow_left₀ (by positivity) le 3)

end SelfNormalized.WildCube.Dense
end
end

/-! ## Comparing ranks at one threshold -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
variable [NeZero n] [NeZero p] {P:RowLaw p} {a:ℝ}

theorem rank_comparison {x:Rows n p} (ap:0<a) (au:a≤1) :
    (wildCDF ν t x<a → maximum .absolute x≤t → wildSingle ν .absolute x a) ∧
    (a≤wildCDF ν t x → wildSingle ν .absolute x a → maximum .absolute x≤t) := by
  constructor
  · intro low sm
    by_contra bad
    obtain ⟨q,lt,hq⟩:=Set.mem_iUnion.mp ((reject_iff ν x ap au).mp bad)
    exact (not_le.mpr low) (le_trans hq (wildCDF_mono ν x (lt.le.trans sm)))
  · intro hi ac
    by_contra! bad
    obtain ⟨q,hq,qm⟩ := exists_rat_btwn bad
    exact (reject_iff ν x ap au).mpr
      (Set.mem_iUnion.mpr ⟨q,qm,le_trans hi (wildCDF_mono ν x hq.le)⟩) ac

theorem paired_comparison {e L J:ℝ}
    (ep:0<η) (eu:η<1/2) (ha:a ∈ Icc η (1-η))
    (v:(sample P n).real (away ν n P t e) ≤ L*e)
    (cov:uniformError P (wildSingle (n:=n) ν .absolute) η ≤ J*e) :
    (meanCDF ν n P t ≤ a-e → rectangleMass P n (cube t) ≤ a+(J+L)*e) ∧
    (a+e ≤ meanCDF ν n P t → a ≤ rectangleMass P n (cube t)+(J+L)*e) := by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let V := {x : Rows n p | maximum .absolute x ≤ t}
  let E:=away ν n P t e
  have z:|μ.real A-a| ≤ J*e := (uniform_iff ep eu P).mp cov a ha
  have w:rectangleMass P n (cube t) = μ.real V := by
    have eq : {x : Rows n p | (fun j => component x j) ∈ cube t} = V := by
      ext x
      simp only [V,cube,mem_setOf_eq,maximum_le_iff,coordScore]
    exact congrArg μ.real eq
  have good (x:Rows n p) (g:x∉E): |wildCDF ν t x-meanCDF ν n P t|<e:=lt_of_not_ge g
  have b:=fun x:Rows n p=>rank_comparison (x:=x) (ν:=ν) (t:=t) (ep.trans_le ha.1)
    (ha.2.trans (sub_le_self _ ep.le))
  change μ.real E ≤ _ at v
  rw [w]
  constructor
  · intro h
    have sub:V ⊆ A ∪ E := by
      intro x hx
      by_cases g:x∈E
      · exact Or.inr g
      exact Or.inl ((b x).1 (by linarith only [(abs_lt.mp (good x g)).2,h]) hx)
    have q := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le ..)
    linarith only [q,v,(abs_le.mp z).2]
  · intro h
    have sub:A ⊆ V ∪ E := by
      intro x hx
      by_cases g:x∈E
      · exact Or.inr g
      exact Or.inl ((b x).2 (by linarith only [(abs_lt.mp (good x g)).1,h]) hx)
    have q := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le ..)
    linarith only [q,v,(abs_le.mp z).1]

end SelfNormalized.WildCube.Dense
end
end

/-! ## Reversing the coverage comparison -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
variable {P:RowLaw p} {A:Mat p}

theorem reverse_transfer [NeZero n] [NeZero p] {C J L e:ℝ}
    (ep:0<η) (eu:η<1/2) (cp:0<C) (jp:0<J) (lp:0<L) (en:0<e)
    (central:curve A t ∈ Icc (2*η) (1-2*η))
    (pop:|rectangleMass P n (cube t)-curve A t|≤C*e)
    (v:(∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n)≤L*e^3)
    (cov:uniformError P (wildSingle (n:=n) ν .absolute) η ≤ J*e) :
    |meanCDF ν n P t-curve A t| ≤ (C+J+L+2+(C+J+L+1)/η)*e := by
  let d:=(C+J+L+1)*e
  have dp:0<d:=by unfold d;positivity
  by_cases small:d≤η
  · have pl:curve A t-d∈Icc η (1-η) := ⟨by linarith [central.1],by linarith [central.2]⟩
    have pu:curve A t+d∈Icc η (1-η) := ⟨by linarith [central.1],by linarith [central.2]⟩
    have q:=away_bound ν n P t en v
    have a:= (paired_comparison ep eu pl q cov).1
    have b:= (paired_comparison ep eu pu q cov).2
    have low:curve A t-d-e < meanCDF ν n P t := by
      by_contra! bad
      have j:=a bad
      unfold d at j
      linarith only [j,en,(abs_le.mp pop).1]
    have high:meanCDF ν n P t < curve A t+d+e := by
      by_contra! bad
      have j:=b bad
      unfold d at j
      linarith only [j,en,(abs_le.mp pop).2]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show 0≤(C+J+L+1)/η by positivity)) en.le)
    unfold d at low high
    exact abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩
  · have q:1≤(C+J+L+1)/η*e:=by
      rw [div_mul_eq_mul_div,le_div_iff₀ ep,one_mul]
      exact (le_of_not_ge small)
    exact (mean_unit A P ν n t).trans (q.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) en.le))

/-- A converse on a smaller central interval. Latent is used only
to make the variance contribution small at high dimension. -/
theorem centering_necessary {β M b ρ J:ℝ} (l u:ℝ) (jp:0<J)
    (h:Parameters ν B η β M κ K b ρ) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Mat p) (e:ℝ), Data S M κ K b ρ n P →
      (∀i j,(∑ k,A i k*A j k)=correl P i j) → Latent P l u →
      relaxed n p ≤ e → (decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ J*e →
      ∀t, curve A t ∈ Icc (2*η) (1-2*η) → |meanCDF ν n P t-rawMean ν P n t| ≤ C*e := by
  have ep := h.eta_pos
  have kp := h.lower.trans_le h.ordered
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨H,T,jh,_,raw⟩ := before_centering h
  let L := multiplierCost l u*scaleFactor K B (2*η)
  have lp : 0 < L := mul_pos (multiplierCost_pos ..) (by unfold scaleFactor;positivity)
  refine ⟨C+J+L+2+(C+J+L+1)/η+H,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A e data fac gen re dim cov t ct
  have epos := (relaxed_pos n p).trans_le re
  have hp:0<2*η:=by positivity
  have v:(∫x,errSq ν t (meanCDF ν n P t) x ∂sample P n)≤L*e^3:=by
    apply (latent_variance h.weights gen (radius_nonneg hp ct) n).trans
    have z := price_decay data fac kp hp ct (B:=B)
    rw [show L=multiplierCost l u*scaleFactor K B (2*η) from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left dim
      (by unfold scaleFactor;positivity))) (multiplierCost_pos ..).le
  have a := (pop n p P A (data.restrict (le_max_left ..)) fac t).trans
    (mul_le_mul_of_nonneg_left re cp.le)
  have w:=reverse_transfer ep h.eta_lt cp jp lp epos ct a v cov
  have z:= (raw n p P A (data.restrict (le_max_right ..)) fac t).1.trans
    (mul_le_mul_of_nonneg_left re jh.le)
  apply (abs_sub_le _ (curve A t) _).trans
  rw [add_mul,abs_sub_comm (curve A t)]
  exact add_le_add w z

end SelfNormalized.WildCube.Dense
end
end

/-! ## Equivalence on all central intervals -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
variable {l u β M b ρ : ℝ}

/-- Uniform over all large dimensions, for every interior interval. -/
def HighCoverage (ν:ProbabilityMeasure ℝ) (B l u M κ K b ρ:ℝ) : Prop :=
  ∀ η:ℝ,0<η→η<1/2→∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
    3*log n ≤ slope B*log p → ∀ P:RowLaw p,
    Data S M κ K b ρ n P → Latent P l u →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*relaxed n p

/-- The unsigned magnitude is taken after integrating over the observations.
There is no random threshold or bootstrap inversion in this statement. -/
def HighCentering (ν:ProbabilityMeasure ℝ) (B l u M κ K b ρ:ℝ) : Prop :=
  ∀ η:ℝ,0<η→η<1/2→∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
    3*log n ≤ slope B*log p → ∀ (P:RowLaw p) (A:Mat p),
    Data S M κ K b ρ n P → (∀i j,(∑ k,A i k*A j k)=correl P i j) → Latent P l u →
    ∀t,curve A t ∈ Icc η (1-η) →
    |meanCDF ν n P t - rawMean ν P n t| ≤ C*relaxed n p

theorem high_iff (h:Parameters ν B η β M κ K b ρ) (l u:ℝ) :
    HighCoverage ν B l u M κ K b ρ ↔ HighCentering ν B l u M κ K b ρ := by
  have par (a:ℝ) (ap:0<a) (au:a<1/2) : Parameters ν B a β M κ K b ρ :=
    ⟨h.weights,ap,au,h.beta_pos,h.beta_lt,h.moment,h.lower,
      h.ordered,h.freq_pos,h.gap_lo,h.gap_hi⟩
  have dim (n p:ℕ) [NeZero n] [NeZero p] (grow:3*log n ≤ slope B*log p) :
      (decay B p)^2 ≤ (relaxed n p)^3 := (dimension_decay grow).trans
    (pow_le_pow_left₀ (by positivity) (relaxed_floor (NeZero.pos n) (NeZero.pos p)) 3)
  constructor
  · intro cov a ap au
    have ah:a/2<1/2:=by linarith
    obtain ⟨J,T,jp,_,H⟩:=cov _ (half_pos ap) ah
    obtain ⟨C,S,cp,sp,A⟩:=centering_necessary l u jp (par _ (half_pos ap) ah)
    refine ⟨C,max S T,cp,sp.trans_le (le_max_left ..),?_⟩
    intro n p _ _ grow P U data fac gen t ct
    have cc:=H n p grow P (data.restrict (le_max_right ..)) gen
    exact A n p P U _ (data.restrict (le_max_left ..)) fac gen le_rfl
      (dim n p grow) cc t (by rw [show 2*(a/2)=a by ring]; exact ct)
  · intro shift a ap au
    obtain ⟨J,T,jp,_,H⟩:=shift _ (half_pos ap) (by linarith)
    obtain ⟨C,S,cp,sp,A⟩:=centering_reduction l u (par a ap au)
    refine ⟨C*(J+1),max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
    intro n p _ _ grow P data gen
    obtain ⟨U,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
    have rp:0<relaxed n p:=relaxed_pos n p
    have le:relaxed n p ≤ (J+1)*relaxed n p:=
      le_mul_of_one_le_left rp.le (by linarith)
    rw [mul_assoc]
    apply A n p P U _ (data.restrict (le_max_left ..)) fac gen _ le
      ((dim n p grow).trans (pow_le_pow_left₀ rp.le le 3))
    intro t ct
    apply (H n p grow P U (data.restrict (le_max_right ..)) fac gen t ct).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) rp.le

end SelfNormalized.WildCube.Dense
end
end

/-! ## Frequencies of linear and quadratic terms -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica

def cutoffB (κ:ℝ) := sqrt (2*κ+17)/κ
def baseGap : ℝ := exp (-(1/48:ℝ))
def boundGap : ℝ := (1+baseGap)/2
theorem base_lt : baseGap<1:=by unfold baseGap;apply exp_lt_one_iff.mpr;norm_num
theorem bound_lt : boundGap<1:=by unfold boundGap;linarith [base_lt]
theorem bound_nonneg : 0≤boundGap:=by unfold boundGap baseGap;positivity

def energy (J:Finset (Fin p)) (v:Vec p) := ∑i∈J,(v i)^2
def cross (J:Finset (Fin p)) (v z:Vec p) := ∑i∈J,(v i)^2*(z i)^2
def alpha (κ:ℝ) (u v z:Vec p) : Vec p := fun i=>sqrt κ*(u i+2*v i*z i)
def beta (κ:ℝ) (v:Vec p) : Vec p := fun i=>κ*v i

theorem bound_energy (J:Finset (Fin p)) (u v z:Vec p) :
    κ^2*energy J v ≤ Replica.size J (alpha κ u v z) (beta κ v) := by
  unfold Replica.size energy beta
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem high_frequency (kp:0<κ) (J:Finset (Fin p)) (u v z:Vec p)
    (sz:(cutoffB κ)^2 ≤ Replica.size J u v)
    (lo:Replica.size J (alpha κ u v z) (beta κ v)<1) :
    2 ≤ κ^2*cross J v z := by
  have q:=bound_energy (κ:=κ) J u v z
  have id:κ^2*energy J u≤2*κ*Replica.size J (alpha κ u v z) (beta κ v)+8*κ^2*cross J v z := by
    unfold energy Replica.size cross
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro i _
    rw [alpha,mul_pow,sq_sqrt kp.le]
    nlinarith only [mul_nonneg (sq_nonneg κ) (sq_nonneg (u i+4*v i*z i)),
      mul_nonneg kp.le (sq_nonneg (beta κ v i))]
  unfold cutoffB Replica.size at sz
  rw [div_pow,sq_sqrt (by positivity),div_le_iff₀ (sq_pos_of_pos kp),Finset.sum_add_distrib] at sz
  change 2*κ+17 ≤ (energy J u+energy J v)*κ^2 at sz
  nlinarith only [sz,id,q,lo,mul_lt_mul_of_pos_left lo kp]

theorem gaussian_gap (J:Finset (Fin p)) (ne:J.Nonempty) (u v:Vec p)
    (sz:1≤Replica.size J u v) :
    ‖∫ x, Replica.wave (lin J u x + quad J v x) ∂iidNormal p‖ ≤ baseGap := by
  have q := (Cone.normal_data p 1 p).gap J ne
    (by simpa using Finset.card_le_univ J) u v (by rw [one_pow];exact sz)
  rw [phase_norm] at q
  exact q

theorem translated_gap (kp:0<κ) (J:Finset (Fin p)) (ne:J.Nonempty) (u v z:Vec p)
    (sz:1≤Replica.size J (alpha κ u v z) (beta κ v)) :
    ‖∫ x, Replica.wave (lin J u (z+sqrt κ • x)+quad J v (z+sqrt κ • x))
      ∂iidNormal p‖ ≤ baseGap := by
  have eq (x:Vec p) : lin J u (z+sqrt κ • x)+quad J v (z+sqrt κ • x)=
      (lin J (alpha κ u v z) x + quad J (beta κ v) x)+(lin J u z+quad J v z) := by
    unfold lin quad
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,alpha,beta,add_sq,mul_pow,sq_sqrt kp.le]
    ring
  simp_rw [eq]
  rw [Replica.wave_shift _ (fun x=>lin J (alpha κ u v z) x + quad J (beta κ v) x)
    (lin J u z+quad J v z)]
  exact gaussian_gap J ne _ _ sz

end SelfNormalized.WildCube.Dense
end
end

/-! ## The projected gap for a Gaussian row -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica
variable {P:RowLaw p} {A C:Mat p}

theorem noise_integral (rep:Representation P A) (std:standardRows P)
    (dec:A*Aᵀ=C*Cᵀ+diag p κ) (kp:0<κ)
    (J:Finset (Fin p)) (v:Vec p) :
    Integrable (fun x=>cross J v (C.mulVec x)) (iidNormal p) ∧
      (∫x,cross J v (C.mulVec x) ∂iidNormal p) ≤ energy J v := by
  have col (i:Fin p) : Integrable (fun z=>(C.mulVec z i)^2) (iidNormal p) ∧
      (∫z,(C.mulVec z i)^2 ∂iidNormal p) ≤ 1 := by
    obtain ⟨_,ig,_,eq⟩:=EmpiricalCalibration.gaussian_linear_moments (C i) (C i)
    simp only [EmpiricalCalibration.gaussLin,Occupancy.aff,zero_add] at ig eq
    have g: (A*Aᵀ) i i=1:=(rep.gram i i).trans (std i).2
    rw [dec,Matrix.add_apply,diag,Matrix.diagonal_apply_eq] at g
    change (∑j,C i j*C i j)+κ=1 at g
    simp only [pow_two]
    exact ⟨ig,eq.trans_le (by linarith only [g,kp])⟩
  have ii(i:Fin p) := (col i).1.const_mul ((v i)^2)
  unfold cross energy
  refine ⟨integrable_finset_sum J (fun i _=>ii i),?_⟩
  rw [integral_finset_sum _ (fun i _=>ii i)]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (col i).2

theorem noise_split (rep:Representation P A) (dec:A*Aᵀ=C*Cᵀ+diag p κ)
    (kp:0<κ) : MeasurePreserving (fun z:Vec p × Vec p=> C.mulVec z.1+sqrt κ • z.2)
      ((iidNormal p).prod (iidNormal p)) (P:Measure (Vec p)) := by
  have eq:A*Aᵀ=C*Cᵀ+(sqrt κ • (1:Mat p))*(sqrt κ • (1:Mat p))ᵀ:=by
    rw [gram_diag,sq_sqrt kp.le,dec]
  rw [rep.law]
  have a:=sum_law _ _ _ eq
  have e:gaussSum C (sqrt κ • (1:Mat p))=
      fun z:Vec p × Vec p=>C.mulVec z.1+sqrt κ • z.2 := by
    funext z
    unfold gaussSum
    congr 1
    exact congrFun (push_identity (sqrt κ) (fun _:Fin 1=>z.2)) 0
  rw [e] at a;exact a

theorem gap_direct (rep:Representation P A) (std:standardRows P)
    (sp:spectralBounds P κ K) (kp:0<κ) (m:ℕ) :
    projectedGap P m (cutoffB κ) boundGap := by
  intro J ne _ u v sz
  obtain ⟨C,dec⟩:=GrowingGaussian.exists_residual_factor A (κ:=κ) (fun x=>(form rep sp x).1)
  have q:=noise_split rep dec kp
  let M:=iidNormal p
  haveI:IsProbabilityMeasure M:=Measure.pi.instIsProbabilityMeasure _
  let f:=fun x:Vec p=>lin J u x+quad J v x
  have fm : Measurable f:=by unfold f lin quad;fun_prop
  let g:=fun w:Vec p × Vec p=>Replica.wave (f (C.mulVec w.1+sqrt κ • w.2))
  have gi : Integrable g (M.prod M):=Replica.wave_int (fm.comp q.measurable)
  have pm : Measurable (fun x=>Replica.wave (f x)):=by unfold Replica.wave;fun_prop
  rw [phase_norm,Replica.transform,←q.map_eq,
    integral_map q.measurable.aemeasurable pm.aestronglyMeasurable]
  change ‖∫z,g z ∂M.prod M‖ ≤ _
  rw [integral_prod g gi]
  apply (norm_integral_le_integral_norm _).trans
  have ub:0≤1-baseGap:=sub_nonneg.mpr base_lt.le
  by_cases big:1≤κ^2*energy J v
  · have pt (x:Vec p) : ‖∫y,g (x,y) ∂M‖ ≤ baseGap :=
      translated_gap kp J ne u v (C.mulVec x) (big.trans (bound_energy ..))
    apply (integral_mono gi.integral_prod_left.norm (integrable_const _) pt).trans
    rw [integral_const,measureReal_univ_eq_one,one_smul,boundGap]
    linarith
  let a:=(1-baseGap)/2*κ^2
  have an:0≤a:=by unfold a;positivity
  obtain ⟨fi,ubf⟩:=noise_integral rep std dec kp J v
  have pt (x:Vec p) : ‖∫y,g (x,y) ∂M‖ ≤ baseGap+a*cross J v (C.mulVec x) := by
    by_cases high:1≤Replica.size J (alpha κ u v (C.mulVec x)) (beta κ v)
    · apply (translated_gap kp J ne u v _ high).trans
      exact le_add_of_nonneg_right (mul_nonneg an (by unfold cross;positivity))
    apply (Replica.wave_bound M (fun y=>f (C.mulVec x+sqrt κ • y))).trans
    have lo:=high_frequency kp J u v (C.mulVec x) sz (lt_of_not_ge high)
    unfold a
    linarith only [mul_le_mul_of_nonneg_left lo ub]
  apply (integral_mono gi.integral_prod_left.norm
    ((integrable_const _).add (fi.const_mul a)) pt).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (fi.const_mul a),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,boundGap]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ubf an)).trans
  unfold a
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge big) ub]

end SelfNormalized.WildCube.Dense
end
end

/-! ## Fourth moments and parameters -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

variable {P:RowLaw p} {A:Mat p}

theorem gaussian_fourth (rep:Representation P A) (std:standardRows P) :
    momentBound P 4 3 := by
  intro j
  have law:MeasurePreserving (fun x=>x j) (P:Measure (Vec p)) normalRef := by
    refine ⟨measurable_pi_apply _,?_⟩
    rw [rep.law]
    exact ProjectedSandwich.factorLaw_marginal _ (fun i=>(rep.gram i i).trans (std i).2) _
  have f(x:ℝ): |x|^(4:ℝ)=x^4:=by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide:Even 4)]
  have u : (∫x:Vec p,x j^4 ∂(P:Measure (Vec p)))=3 := by
    have eq:=integral_map (μ:=(P:Measure (Vec p))) law.measurable.aemeasurable
      (show Measurable (fun y:ℝ=>y^4) by fun_prop).aestronglyMeasurable
    rw [law.map_eq,normal_moment_24.2] at eq
    exact eq.symm
  simp_rw [f]
  refine ⟨?_,u.le⟩
  by_contra bad
  linarith only [u,integral_undef bad]

theorem gaussian_data (rep:Representation P A) (std:standardRows P)
    (sp:spectralBounds P κ K) (kp:0<κ) (S:ℝ) (n:ℕ) :
    Data S 3 κ K (cutoffB κ) boundGap n P :=
  ⟨std,gaussian_fourth rep std,sp,gap_direct rep std sp kp _⟩

theorem gaussian_parameters (h:matching ν B) (hp:0<η) (hu:η<1/2) (kp:0<κ) (ku:κ≤K) :
    Parameters ν B η (1/4) 3 κ K (cutoffB κ) boundGap :=
  ⟨h,hp,hu,by norm_num,by norm_num,by norm_num,kp,ku,by unfold cutoffB;positivity,
   bound_nonneg,bound_lt⟩

end SelfNormalized.WildCube.Dense
end
end

/-! ## Reflection of the two bootstrap replicas -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
variable {P:RowLaw p} {A:Mat p}
def reflected (P:RowLaw p) := MeasurePreserving (fun x:Vec p=>-x) (P:Measure (Vec p)) (P:Measure (Vec p))

theorem reflected_third (h:reflected P) : RetainedJoin.third P := by
  intro i j k
  have eq := integral_map (μ:=(P:Measure (Vec p))) h.measurable.aemeasurable
    (show Measurable (fun x:Vec p=>x i*x j*x k) by fun_prop).aestronglyMeasurable
  rw [h.map_eq] at eq
  simp only [Pi.neg_apply,neg_mul_neg,neg_mul,neg_neg,mul_neg,integral_neg] at eq
  linarith only [eq]

theorem gaussian_reflected (rep:Representation P A) : reflected P := by
  unfold reflected
  rw [rep.law]
  let L:Vec p→L[ℝ]Vec p:=(Matrix.toLin' A).toContinuousLinearMap
  exact Symmetry.gaussianImage_symmetric (fun _=>1) L

theorem pair_reflected (h:reflected P) (ν:ProbabilityMeasure ℝ) : reflected (pairLaw P ν) := by
  let f:=Prod.map (fun x:Vec p=>-x) (id:ℝ×ℝ→ℝ×ℝ)
  have hs:MeasurePreserving f (pairBase P ν) (pairBase P ν) :=
    MeasurePreserving.prod h (MeasurePreserving.id _)
  have comm: (fun x:Vec (p+p)=>-x) ∘ Replica.join = (Replica.join (p:=p)) ∘ f := by
    ext w i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply,Pi.neg_apply,f,Prod.map,Replica.join,Fin.append_left,Fin.append_right,neg_mul,id_eq]
    | right i => simp only [Function.comp_apply,Pi.neg_apply,f,Prod.map,Replica.join,Fin.append_left,Fin.append_right,neg_mul,id_eq]
  refine ⟨measurable_neg,?_⟩
  change ((pairBase P ν).map Replica.join).map _ = (pairBase P ν).map Replica.join
  rw [Measure.map_map measurable_neg join_meas,comm,← Measure.map_map join_meas hs.measurable,hs.map_eq]



end SelfNormalized.WildCube.Dense
end
end

/-! ## A quadratic logarithmic bound from zero skewness -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

open Replica EmpiricalCube
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
variable {β M b ρ : ℝ}

def target (n p:ℕ) := (ell p)^2*(1+log n)^5/(n:ℝ)
def quadratic (n p:ℕ) := (logSize n p)^2/(n:ℝ)

theorem q_nonneg (n p:ℕ): 0 ≤ quadratic n p := by unfold quadratic; positivity

theorem q_floor (n p:ℕ) [NeZero n] [NeZero p]: 1/(n:ℝ) ≤ quadratic n p :=
  div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one n p)) (Nat.cast_nonneg _)

theorem q_budget (n p:ℕ) [NeZero n] [NeZero p]: quadratic n p ≤ target n p := by
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast NeZero.pos p)
  have e: logSize n p ≤ ell p*(1+log n) := by
    unfold logSize ell
    linarith only [mul_nonneg ln lp]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (pow_le_pow_left₀ (zero_le_one.trans (logSize_ge_one n p)) e 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (sq_nonneg _)

theorem target_pos (n p:ℕ) [NeZero n] [NeZero p] : 0<target n p :=
  lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast NeZero.pos n)) ((q_floor n p).trans (q_budget n p))

theorem zero_rate (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Mat p), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) → RetainedJoin.third P →
      ∀ E, isRectangle E → |rectangleMass P n E - gaussianBoundary A E 0| ≤ C * target n p := by
  obtain ⟨C,S,cp,sp,H⟩:= PopulationTheorems.theorem_2_1_zero (q:=4) (by norm_num)
    le_rfl m0 kp Kp bp r0 r1
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A h fac zero E e
  have hn:=NeZero.pos n
  have hp:=NeZero.pos p
  have bound := H n p hn hp P A h.std h.fourth h.spectrum fac h.gap zero E e
  rw [show (4+1:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast,RowCoefficient.fourthTail hp] at bound
  have lp:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hp))
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have cap: PopulationAssembly.logCut ((ell p)^2 / (n:ℝ)) ≤ 1+log n := by
    unfold PopulationAssembly.logCut
    apply add_le_add le_rfl
    refine max_le (log_nonneg (by exact_mod_cast hn)) (Real.log_le_log (by positivity) ?_)
    rw [inv_div]
    exact div_le_self np.le (one_le_pow₀ lp)
  have pos: 0 ≤ PopulationAssembly.logCut ((ell p)^2 / (n:ℝ)) :=
    add_nonneg zero_le_one (le_max_left ..)
  unfold target
  rw [mul_div_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos cap 5) (by positivity)) cp.le)

theorem twice_target [NeZero n] [NeZero p] : target n (p+p) ≤ 4*target n p := by
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast NeZero.pos p)
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)
  have dp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have l : ell (p+p) ≤ 2*ell p := by
    unfold ell
    rw [Nat.cast_add,← two_mul,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) dp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have pos : 0 ≤ ell (p+p) := by
    unfold ell
    have h : 1 ≤ ((p+p:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+p from by have := NeZero.pos p; omega)
    linarith [log_nonneg h]
  unfold target
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have k : 0 ≤ (1+log n)^5 := by positivity
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos l 2) k]

end SelfNormalized.WildCube.Dense
end
end

/-! ## The uncentered conditional distribution -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open Replica EmpiricalCube
variable {β M b ρ:ℝ}
theorem q_pair_rate (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → reflected P →
    PairEstimate ν P n A (C * target n p) := by
  obtain ⟨d,dp,du,drv⟩ := damping_exists h.weights.1
  have d0 : 0 ≤ 1-d*(1-ρ) := by
    linarith only [mul_le_mul_of_nonneg_right du (sub_nonneg.mpr h.gap_hi.le),h.gap_lo]
  have d1 : 1-d*(1-ρ) < 1 := sub_lt_self _ (mul_pos dp (sub_pos.mpr h.gap_hi))
  obtain ⟨C,S,cp,sp,pop⟩ := zero_rate (mul_nonneg h.moment (show 0 ≤ B^4 by positivity))
    h.lower (h.lower.trans_le h.ordered) (mul_pos (show (0:ℝ)<2 by norm_num) h.freq_pos) d0 d1
  refine ⟨C*4,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac sym E T e t
  letI : NeZero (p+p) := ⟨by have := NeZero.pos p; omega⟩
  have joint : Data S (M*B^4) κ K (2*b) (1-d*(1-ρ)) n (pairLaw P ν) :=
    ⟨pair_standard data.std h.weights,pair_fourth data.fourth h.weights h.moment,
      pair_spectrum data.spectrum h.weights,pair_gap dp drv h.freq_pos data.gap⟩
  have res := pop n (p+p) (pairLaw P ν) (twin A) joint (twin_factor h.weights fac)
    (reflected_third (pair_reflected sym ν)) _ (tensor_test e t).rect
  rw [← G_eq _ (tensor_test e t),G_tensor A e t] at res
  rw [(raw_product n P ν e t).2]
  exact res.trans ((mul_le_mul_of_nonneg_left twice_target cp.le).trans_eq (mul_assoc _ _ _).symm)

/-- Simultaneous unconditional mean and squared-error estimates for the
auxiliary raw CDF with arbitrary dependent coordinates. -/
theorem q_before_centering (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → reflected P → ∀ t : ℝ,
      |(∫ x, rawCDF ν t x ∂sample P n) - curve A t| ≤ C*target n p ∧
      (∫ x, (rawCDF ν t x-curve A t)^2 ∂sample P n) ≤ 3*(C*target n p) := by
  obtain ⟨C,S,cp,sp,H⟩ := q_pair_rate h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac sym t
  have e := H n p P A data fac sym
  rw [curve_law]
  exact ⟨e.mean (cube_test p t),e.square (cube_test p t)⟩

end SelfNormalized.WildCube.Dense
end
end

/-! ## Small denominators and large weights -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves OrdinaryWildThreeHalves.Move Finset
variable [NeZero n] [NeZero p] {M:ℝ}
theorem q_exp_cost (n p : ℕ) [NeZero n] [NeZero p] :
    2*(p:ℝ)*exp (-3*logSize n p) ≤ 2*quadratic n p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := logSize_ge_one n p
  have a : exp (-3*logSize n p) ≤ exp (-(log n + log p)) := by
    apply exp_le_exp.mpr
    unfold logSize at *
    linarith
  rw [exp_neg,exp_add,exp_log hn,exp_log hp] at a
  rw [quadratic]
  calc
    _ ≤ 2*(p:ℝ)*((n:ℝ)*p)⁻¹ := mul_le_mul_of_nonneg_left a (by positivity)
    _ = 2*(1/(n:ℝ)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (one_le_pow₀ d) hn.le) (by norm_num)

theorem q_weight_tail (ν : ProbabilityMeasure ℝ) (weights : weightClass ν B)
    (bp : 0 ≤ B) (small : scale n p * B ≤ 1) :
    (OrdinaryWildThreeHalves.sample ν n).real (unusuallyLarge n p) ≤ 2*quadratic n p := by
  let f := cut B
  have eq : f =ᵐ[(ν : Measure ℝ)] (fun w => w) := by
    filter_upwards [weights.2.2] with w hw
    simp [f,cut,hw]
  have me : |∫ x, f x ∂(ν : Measure ℝ)| ≤ 0 := by
    rw [integral_congr_ae eq,weights.1,abs_zero]
  have var : (∫ x, (f x)^2 ∂(ν : Measure ℝ)) ≤ 1 := by
    rw [integral_congr_ae (show (fun x => f x^2) =ᵐ[(ν : Measure ℝ)] (fun x => x^2)
      from eq.pow_const 2),weights.2.1]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sp : 0 < scale n p := div_pos (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
    (sqrt_pos.mpr np)
  have h := variance_sensitive_average ν (n:=n) (d:=4*scale n p) f (cut_measurable B)
    (abs_cut_cap bp) sp small me var
  have ev : unusuallyLarge n p =ᵐ[OrdinaryWildThreeHalves.sample ν n] {x | 4*scale n p ≤ |blockAverage univ f x|} := by
    have g : ∀ᵐ w ∂OrdinaryWildThreeHalves.sample ν n, ∀ i, f (w i) = w i := by
      apply ae_all_iff.mpr
      intro i
      exact Measure.pi_eval_preimage_null (fun _ : Fin n => (ν : Measure ℝ)) (i:=i)
        (s:={w | ¬ f w = w}) (ae_iff.mp eq)
    filter_upwards [g] with x hx
    change (4*scale n p ≤ |(∑ i, x i)/(n:ℝ)|) = (4*scale n p ≤ |(∑ i, f (x i))/(n:ℝ)|)
    simp only [hx]
  have e : (n:ℝ)*(scale n p*0 + (scale n p)^2*1 - scale n p*(4*scale n p)) =
      -3*logSize n p := by
    have t := (eq_div_iff np.ne').mp (scale_sq n p)
    linarith only [t]
  rw [e] at h
  rw [measureReal_congr ev]
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  exact h.trans ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2*p)
    (exp_pos _).le).trans (q_exp_cost n p))

theorem q_denom_tail (P : ProbabilityMeasure (OrdinaryWildThreeHalves.Vec p)) (ν : ProbabilityMeasure ℝ)
    (data : dataClass P M κ K) (weights : weightClass ν B) (mp : 0 ≤ M)
    (small : 3*logSize n p*denomSize M B ≤ n) :
    ((OrdinaryWildThreeHalves.sample P n).prod (OrdinaryWildThreeHalves.sample ν n)).real (short n p) ≤ 2*quadratic n p := by
  let Q := dataWeightLaw P ν
  let e := MeasurableEquiv.arrowProdEquivProdArrow (OrdinaryWildThreeHalves.Vec p) ℝ (Fin n)
  have law : MeasurePreserving e (OrdinaryWildThreeHalves.sample Q n) ((OrdinaryWildThreeHalves.sample P n).prod (OrdinaryWildThreeHalves.sample ν n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n => (P:Measure (OrdinaryWildThreeHalves.Vec p)))
      (fun _:Fin n => (ν:Measure ℝ))
  let S := fun j : Fin p => {z : OrdinaryWildThreeHalves.Rows n p × OrdinaryWildThreeHalves.Vec n | (∑ i, (z.2 i*z.1 i j)^2) < (n:ℝ)/4}
  have per (j : Fin p) : ((OrdinaryWildThreeHalves.sample P n).prod (OrdinaryWildThreeHalves.sample ν n)).real (S j) ≤ 2*exp (-3*logSize n p) := by
    let R := weightPairLaw P ν j
    have mpair : MeasurePreserving (fun x : Fin n → OrdinaryWildThreeHalves.Vec p × ℝ => fun i => weightPair j (x i))
        (OrdinaryWildThreeHalves.sample Q n) (OrdinaryWildThreeHalves.sample R n) := by
      apply measurePreserving_pi
      intro i
      exact ⟨weightPair_meas j,rfl⟩
    have row := (weightPair_data P ν j data weights).1 0
    have si : Integrable (fun x => x 0 ^ 2) (R : Measure (OrdinaryWildThreeHalves.Vec 2)) := by
      by_contra bad
      have v := row.2.1
      change (∫ x, x 0 ^ 2 ∂(R : Measure (OrdinaryWildThreeHalves.Vec 2))) = 1 at v
      rw [integral_undef bad] at v
      norm_num at v
    have t := square_sum_lower_tail R n (fun x => x 0) (measurable_pi_apply 0)
      row.2.2.1 si row.2.1 row.2.2.2
    have mb : MeasurableSet {x : OrdinaryWildThreeHalves.Rows n 2 | (∑ i, (x i 0)^2) < (n:ℝ)/4} :=
      measurableSet_lt (by fun_prop) measurable_const
    have em : MeasurableSet (S j) := measurableSet_lt (by fun_prop) measurable_const
    have dpos : 0 < denomSize M B := by unfold denomSize; positivity
    have ex : -(n:ℝ)/denomSize M B ≤ -3*logSize n p := by
      rw [div_le_iff₀ dpos]
      linarith only [small]
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans _ t
    exact le_of_eq ((congrArg ENNReal.toReal (law.measure_preimage em.nullMeasurableSet)).symm.trans
      (congrArg ENNReal.toReal (mpair.measure_preimage mb.nullMeasurableSet)))
  have sub : short n p ⊆ ⋃ j, S j := fun _ h => Set.mem_iUnion.mpr h
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le S)).trans
  apply (sum_le_sum (s:=univ) fun j _ => per j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (q_exp_cost n p)

end SelfNormalized.WildCube.Dense
end
end

/-! ## Comparing centered and uncentered probabilities -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize square_sum_lower_tail)
variable [NeZero n] [NeZero p]
theorem q_fixed_weight {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) (std : standardRows P) (w : Fin n → ℝ) (reg : regularWeights n p B w)
    (sm : fraction n p B ≤ 1/2) (tp : 0 ≤ t) :
    let μ := sample P n
    let r := fun s => μ.real (sectionAt (rawEvent n p s) w)
    let m := μ.real (sectionAt (fitEvent n p t) w)
    let loss := μ.real (sectionAt (short n p) w) + 8*quadratic n p
    r (t-tol n p B t) ≤ m + loss ∧ m ≤ r (t+tol n p B t) + loss := by
  intro μ r m loss
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  obtain ⟨Q,E,me,cost,h⟩ := column_comparison w reg sm tp
  let U := fun j : Fin p => {x : Rows n p | (fun i => x i j) ∈ E}
  have each (j : Fin p) : μ.real (U j) ≤ 8*exp (-3*logSize n p) := by
    have mp : MeasurePreserving (fun x : Rows n p => fun i => x i j) μ (iidNormal n) :=
      gLaw.column std j n
    exact (congrArg ENNReal.toReal (mp.measure_preimage me.nullMeasurableSet)).trans_le cost
  have eu : μ.real (⋃ j, U j) ≤ 8*quadratic n p := by
    apply ((measureReal_iUnion_fintype_le U).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [q_exp_cost n p]
  let bad := sectionAt (short n p) w ∪ (⋃ j, U j)
  have bl : μ.real bad ≤ loss := (measureReal_union_le ..).trans (add_le_add le_rfl eu)
  let V := rotateRows p Q ⁻¹' sectionAt (fitEvent n p t) w
  have ve : μ.real V = m := congrArg ENNReal.toReal
    ((gLaw.invariant Q).measure_preimage (section_meas (passes_meas t) w).nullMeasurableSet)
  have test (x : Rows n p) : x ∈ V ↔
      ∀ j : Fin p, score w (rot Q (fun i => x i j)) ≤ t := passes_iff t _ _
  have good (x : Rows n p) (xx : x ∉ bad) (j : Fin p) :=
    h (fun i => x i j) (fun hz => xx (Or.inr (mem_iUnion.mpr ⟨j,hz⟩)))
      (le_of_not_gt (fun low => xx (Or.inl ⟨j,low⟩)))
  have glue {F G : Set (Rows n p)} (H : ∀ x, x ∈ F → x ∉ bad → x ∈ G) :
      μ.real F ≤ μ.real G + loss := by
    apply le_trans _ ((measureReal_union_le ..).trans (add_le_add le_rfl bl))
    exact measureReal_mono fun x hx => or_iff_not_imp_right.mpr (H x hx)
  rw [←ve]
  exact ⟨glue (fun x ha ok => (test x).mpr (fun j => (good x ok j).1 (ha j))),
    glue (fun x ha ok j => (good x ok j).2 ((test x).mp ha j))⟩

theorem q_unusual_prob {M : ℝ} (mp : 0 ≤ M) (h : matching ν B)
    (sm : scale n p*B ≤ 1) (dm : 3*logSize n p*denomSize M B ≤ n) :
    (weights ν n).real (unusual n p B) ≤ 4*quadratic n p := by
  have wt := transfer_weight h
  obtain ⟨x,hx⟩ := h.2.1.exists
  have bp := (abs_nonneg _).trans hx
  have m := q_weight_tail ν wt bp sm
  have v := support_null ν wt n
  have fi : Integrable (fun x => x^4) (ν : Measure ℝ) := by
    apply (integrable_const (B^4)).mono' (by fun_prop)
    filter_upwards [h.2.1] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have xi : Integrable (fun x => x^2) (ν : Measure ℝ) := by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans wt.2.1)
  have f : (∫ x, x^4 ∂(ν : Measure ℝ)) ≤ (1+M)*(1+B^4) := by
    have bound : (∫ x, x^4 ∂(ν : Measure ℝ)) ≤ ∫ _x, B^4 ∂(ν : Measure ℝ) := by
      apply integral_mono_ae fi (integrable_const _)
      filter_upwards [h.2.1] with z hz
      exact (le_abs_self _).trans ((abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 4))
    rw [integral_const,measureReal_univ_eq_one,one_smul] at bound
    nlinarith only [bound,mp,mul_nonneg mp (show 0 ≤ B^4 by positivity)]
  have d := square_sum_lower_tail ν n (fun x => x) measurable_id fi xi wt.2.1 f
  have e : -(n:ℝ)/denomSize M B ≤ -3*logSize n p := by
    rw [div_le_iff₀ (by unfold denomSize; positivity)]
    linarith only [dm]
  have lp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have b := d.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 2*p)
      (exp_nonneg _)).trans (q_exp_cost n p)))
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add v.le m)) b) |>.trans_eq (by ring))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w bad
  by_contra hh
  rw [mem_union,mem_union,not_or,not_or] at hh
  exact bad ⟨not_not.mp hh.1.1,le_of_not_ge hh.1.2,le_of_not_gt hh.2⟩

theorem q_centered_sandwich {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (h : matching ν B)
    (sm : scale n p*B ≤ 1) (dm : 3*logSize n p*denomSize M B ≤ n)
    (f : fraction n p B ≤ 1/2) (tp : 0 ≤ t) :
    let m := meanCDF ν n P t
    let r := 14*quadratic n p
    rawMean ν P n (t-tol n p B t) ≤ m + r ∧
    m ≤ rawMean ν P n (t+tol n p B t) + r := by
  intro m r
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let N := weights ν n
  let I := fun (E : Set (Rows n p × (Fin n → ℝ))) w => μ.real (sectionAt E w)
  let q := I (fitEvent n p t)
  let g := fun u => I (rawEvent n p u)
  have eq : m = ∫ w, q w ∂N := (switch μ N _ (passes_meas t)).2
  have ge (s : ℝ) : rawMean ν P n s = ∫ w, g s w ∂N :=
    (switch μ N _ (raw_event_meas n p s)).2
  have qi : Integrable q N := sections_int μ N (passes_meas t)
  have gi (s) : Integrable (g s) N := sections_int μ N (raw_event_meas n p s)
  let E := unusual n p B
  let Z := fun w => (I (short n p) w + 8*quadratic n p) + E.indicator (fun _ => (1:ℝ)) w
  have i : Integrable (I (short n p)) N := sections_int μ N (short_meas n p)
  have ii : Integrable (fun w => I (short n p) w + 8*quadratic n p) N :=
    i.add (integrable_const _)
  have j := (integrable_const (μ:=N) (1:ℝ)).indicator (unusual_m n p B)
  have iz : Integrable Z N := ii.add j
  have lim : (∫ w, Z w ∂N) ≤ r := by
    have sq := q_denom_tail P ν (design data) (transfer_weight h)
      mp dm
    have zs : (∫ w, I (short n p) w ∂N) ≤ 2*quadratic n p :=
      (switch μ N _ (short_meas n p)).2.symm.trans_le
        ((slice μ N _ (short_meas n p)).2.symm.trans_le sq)
    unfold Z
    rw [integral_add ii j,integral_add i (integrable_const _),
      integral_indicator (unusual_m n p B),setIntegral_const,smul_eq_mul,mul_one,
      integral_const,measureReal_univ_eq_one,one_smul]
    have ue : N.real E ≤ 4*quadratic n p := q_unusual_prob mp h sm dm
    unfold r
    linarith only [zs,ue]
  have both (w) : g (t-tol n p B t) w ≤ q w + Z w ∧ q w ≤ g (t+tol n p B t) w + Z w := by
    by_cases reg : regularWeights n p B w
    · unfold Z
      rw [indicator_of_not_mem (show w ∉ E from not_not.mpr reg),add_zero]
      exact q_fixed_weight gLaw data.std w reg f tp
    · have big : 1 ≤ Z w := by
        unfold Z
        rw [indicator_of_mem (show w ∈ E from reg)]
        exact le_add_of_nonneg_left (add_nonneg measureReal_nonneg (mul_nonneg (by norm_num) (q_nonneg n p)))
      exact ⟨measureReal_le_one.trans (big.trans (le_add_of_nonneg_left measureReal_nonneg)),
        measureReal_le_one.trans (big.trans (le_add_of_nonneg_left measureReal_nonneg))⟩
  have glue {f k : (Fin n → ℝ) → ℝ} (fi : Integrable f N) (ki : Integrable k N)
      (bd : ∀ w, f w ≤ k w + Z w) : (∫ w, f w ∂N) ≤ (∫ w, k w ∂N) + r := by
    apply (integral_mono fi (ki.add iz) bd).trans
    simp only [Pi.add_apply]
    rw [integral_add ki iz]
    exact add_le_add le_rfl lim
  rw [eq,ge,ge]
  exact ⟨glue (gi _) qi (fun w => (both w).1),glue qi (gi _) (fun w => (both w).2)⟩

end SelfNormalized.WildCube.Dense
end
end

/-! ## Moving the endpoints -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize logSize_ge_one gaussianSaddleCap
  gaussian_moving_saddle_cap localGaussianSlope)
variable [NeZero n] [NeZero p]

theorem q_threshold {M:ℝ} (small : limitFactor M B η * quadratic n p < 1) :
    scale n p*B ≤ 1 ∧ 3*logSize n p*denomSize M B ≤ n := by
  let D := logSize n p
  let H := limitFactor M B η
  have d1 : 1 ≤ D := logSize_ge_one n p
  have d2 : D ≤ D^2 := by simpa using pow_le_pow_right₀ d1 (show 1 ≤ 2 by decide)
  have dn : 0 ≤ denomSize M B := by unfold denomSize; positivity
  have big : 4 ≤ H := by unfold H limitFactor; linarith [sq_nonneg B,sq_nonneg (windowFactor M B η)]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have bd : H * D^2 < (n:ℝ) := by
    rw [quadratic,←mul_div_assoc,div_lt_iff₀ np,one_mul] at small
    exact small
  constructor
  · have hh : B^2 ≤ H := by
      unfold H limitFactor
      linarith [sq_nonneg (windowFactor M B η)]
    have z : (scale n p*B)^2 ≤ 1 := by
      rw [mul_pow,scale_sq,mul_comm]
      exact (mul_le_mul hh (div_le_div_of_nonneg_right d2 np.le)
        (div_nonneg (zero_le_one.trans d1) np.le) (by linarith)).trans small.le
    nlinarith only [z]
  · have hh : 3*denomSize M B ≤ H := by
      unfold H limitFactor
      linarith [sq_nonneg B,sq_nonneg (windowFactor M B η)]
    rw [mul_right_comm]
    exact (mul_le_mul hh d2 (zero_le_one.trans d1) (by linarith)).trans bd.le
theorem q_bounds {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (small : required M B η * quadratic n p < 1)
    (ep : 0 < η) (eu : η < 1) (_tp : 0 ≤ t)
    (cent : curve A t ∈ Icc η (1-η)) :
    fraction n p B ≤ 1/2 ∧ tol n p B t * sqrt (logSize n p) ≤
      windowCost B η * quadratic n p := by
  have ct := (le_max_left t 0).trans (gaussian_moving_saddle_cap (n:=n) P
    A (design data) gLaw.gram (half_pos ep) (by linarith) (central_abs A ep cent).2)
  let A := gaussianSaddleCap (η/2)
  let L := logSize n p
  have ap : 0 ≤ A := sqrt_nonneg _
  have lp : 1 ≤ L := logSize_ge_one n p
  have ln := zero_le_one.trans lp
  have cp : 0 < coef B := by unfold coef; positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sq : fraction n p B*4 ≤ windowCost B η * quadratic n p := by
    rw [fraction,quadratic,windowCost,div_mul_eq_mul_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ np.le
    have e : L ≤ L^2 := by simpa using pow_le_pow_right₀ lp (show 1 ≤ 2 by decide)
    change 512*coef B*L*4 ≤ 2048*coef B*(1+A)*L^2
    linarith only [mul_le_mul_of_nonneg_left e cp.le,mul_nonneg (mul_nonneg cp.le ap)
      (pow_nonneg ln 2)]
  constructor
  · have lo := (sq.trans (mul_le_mul_of_nonneg_right (constants mp B η).2.2.2
      (q_nonneg n p))).trans small.le
    linarith
  · have sl : t*sqrt L ≤ A*L := (mul_le_mul_of_nonneg_right ct (sqrt_nonneg _)).trans_eq
      (by change A*sqrt L*sqrt L = A*L; rw [mul_assoc,mul_self_sqrt ln])
    rw [tol,mul_assoc,quadratic]
    apply (mul_le_mul_of_nonneg_left sl (by have := fraction_pos n p B; positivity : 0 ≤
      4*fraction n p B)).trans
    rw [fraction,windowCost]
    change 4*(512*coef B*L/n)*(A*L) ≤ 2048*coef B*(1+A)*(L^2/n)
    field_simp
    apply div_le_div_of_nonneg_right _ np.le
    linarith only [mul_nonneg cp.le (pow_nonneg ln 2)]

theorem q_moved {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
    (gLaw : Representation P A) {S M κ K b ρ : ℝ}
    (data : Data S M κ K b ρ n P) (mp : 0 ≤ M) (kp : 0 < K) (small : required M B η * quadratic n p < 1)
    (ep : 0 < η) (eu : η < 1) (tp : 0 ≤ t)
    (cent : curve A t ∈ Icc η (1-η)) {u : ℝ} (near : |u-t| ≤ tol n p B t) :
    |curve A u - curve A t| ≤ shiftCost K B η * quadratic n p := by
  have bd := (q_bounds gLaw data mp small ep eu tp cent).2
  have s := bd.trans ((mul_le_mul_of_nonneg_right (constants mp B η).2.2.2 (q_nonneg n p)).trans small.le)
  have ub := (abs_nonneg _).trans near
  apply (absolute_slope P A (design data) gLaw.gram kp ep eu cent ub s near).trans
  rw [shiftCost,mul_assoc |2*localGaussianSlope K (η/2)|]
  exact mul_le_mul (le_abs_self _) bd (mul_nonneg ub (sqrt_nonneg _)) (abs_nonneg _)

end SelfNormalized.WildCube.Dense
end
end

/-! ## Bias after subtracting the sample mean -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open OrdinaryWildThreeHalves.Move Replica
theorem q_gaussian_bias {β M κ K b ρ : ℝ} (par : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    Representation P A → ∀ t : ℝ, curve A t ∈ Icc η (1-η) →
    |meanCDF ν n P t-curve A t| ≤ C*target n p := by
  obtain ⟨C,S,cp,sp,H⟩ := q_before_centering par
  have ep := par.eta_pos
  have eu := par.eta_lt
  have h := par.weights
  have mp := par.moment
  have kp := par.lower.trans_le par.ordered
  have k := constants mp B η
  have sc : 0 ≤ shiftCost K B η := mul_nonneg (abs_nonneg _) k.1.le
  have rp := k.2.1
  refine ⟨C+(required M B η + shiftCost K B η + 14),S,by positivity,sp,?_⟩
  intro n p _ _ P A data rep t cent
  have r := (target_pos n p).le
  have bg := q_budget n p
  by_cases small : required M B η * quadratic n p < 1
  · obtain ⟨sm,dm⟩ := q_threshold
      ((mul_le_mul_of_nonneg_right k.2.2.1 (q_nonneg n p)).trans_lt small)
    have tp := radius_nonneg ep cent
    have e1 : η < 1 := by linarith
    have g := q_centered_sandwich rep data mp h sm dm (q_bounds rep data mp small ep e1 tp cent).1 tp
    have cost (u) (ne : |u-t| ≤ tol n p B t) :
        |rawMean ν P n u - curve A t| ≤ C * target n p + shiftCost K B η * quadratic n p := by
      have raw := (H n p P A data rep.gram (gaussian_reflected rep) u).1
      exact (abs_sub_le _ (curve A u) _).trans (add_le_add raw (q_moved rep data mp kp small ep e1 tp cent ne))
    have nn : 0 ≤ tol n p B t := by have := fraction_pos n p B; unfold tol; positivity
    have lo := (abs_le.mp (cost (t-tol n p B t)
      (by rw [show t-tol n p B t-t = -tol n p B t by ring,abs_neg,abs_of_nonneg nn]))).1
    have hi := (abs_le.mp (cost (t+tol n p B t) (by simp [abs_of_nonneg nn]))).2
    have big := mul_le_mul_of_nonneg_left bg (show 0 ≤ shiftCost K B η+14 by positivity)
    exact abs_le.mpr ⟨by linarith only [g.1,lo,big,mul_nonneg rp.le r],
      by linarith only [g.2,hi,big,mul_nonneg rp.le r]⟩
  · apply (mean_unit A _ _ _ _).trans
    linarith only [le_of_not_gt small,mul_le_mul_of_nonneg_left bg rp.le,
      mul_nonneg cp.le r,mul_nonneg sc r,r]

end SelfNormalized.WildCube.Dense
end
end

/-! ## Coverage at both endpoints -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open EmpiricalCube Replica
variable {β M b ρ : ℝ}
theorem dense_quadratic (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (e : ℝ),
      Data S M κ K b ρ n P → Representation P A →
      target n p ≤ e → (decay B p)^2 ≤ e^3 →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*e := by
  have ep := h.eta_pos
  have hp := half_pos ep
  have kp := h.lower.trans_le h.ordered
  have h' : Parameters ν B (η/2) β M κ K b ρ :=
    ⟨h.weights,hp,by linarith [h.eta_lt],h.beta_pos,h.beta_lt,h.moment,h.lower,
      h.ordered,h.freq_pos,h.gap_lo,h.gap_hi⟩
  obtain ⟨C,S,cp,sp,pop⟩ := zero_rate h.moment h.lower kp h.freq_pos h.gap_lo h.gap_hi
  obtain ⟨J,T,jp,_,bias⟩ := q_gaussian_bias h'
  let L := multiplierCost κ K*scaleFactor K B (η/2)
  have lp : 0 < L := by exact mul_pos (multiplierCost_pos ..) (by unfold scaleFactor;positivity)
  let W := C + (J+1) + 2*L
  have wp : 0 < W := by unfold W; positivity
  refine ⟨W + 2*(J+1)/η,max S T,by positivity,lt_of_lt_of_le sp (le_max_left ..),?_⟩
  intro n p _ _ P A e data gauss re dim
  have epos := (target_pos n p).trans_le re
  apply centered_transfer P A ep h.eta_lt cp jp lp epos data.std gauss.gram
  · intro t
    exact (pop n p P A (data.restrict (le_max_left ..)) gauss.gram
      (reflected_third (gaussian_reflected gauss)) _ (cube_rectangle t)).trans
      (mul_le_mul_of_nonneg_left re cp.le)
  · intro t ct
    exact (bias n p P A (data.restrict (le_max_right ..)) gauss t ct).trans
      (mul_le_mul_of_nonneg_left re jp.le)
  · intro t ct
    apply (dense_variance gauss data.spectrum h.lower h.ordered h.weights (radius_nonneg hp ct) n).trans
    have z := price_decay data gauss.gram kp hp ct (B:=B)
    rw [show L=multiplierCost κ K*scaleFactor K B (η/2) from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left dim
      (by unfold scaleFactor;positivity))) (multiplierCost_pos ..).le

theorem large_quadratic (h:Parameters ν B η β M κ K b ρ) :
    ∃ C S:ℝ, 0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
      3*log n ≤ slope B*log p → ∀ (P:RowLaw p) (A:Mat p),
      Data S M κ K b ρ n P → Representation P A →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C * target n p := by
  obtain ⟨C,S,cp,sp,est⟩:=dense_quadratic h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ grow P A d g
  exact est n p P A _ d g le_rfl ((dimension_decay grow).trans
    (pow_le_pow_left₀ (by positivity) (((q_floor n p).trans (q_budget n p))) 3))


/-- The lower dimension threshold is polynomial in n. There is no upper restriction.
The spectral assumption concerns the true correlation only. -/
theorem gaussian_coverage (h:matching ν B) (hp:0<η) (hu:η<1/2) (kp:0<κ) (ku:κ≤K) :
    ∃C:ℝ, 0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
      3*log n ≤ slope B*log p → ∀ (P:RowLaw p) (A:Mat p), Representation P A →
      standardRows P → spectralBounds P κ K →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*target n p := by
  obtain ⟨C,S,cp,_,est⟩:=large_quadratic (gaussian_parameters h hp hu kp ku)
  refine ⟨C,cp,?_⟩
  intro n p _ _ dim P A rep std sp
  exact est n p dim P A (gaussian_data rep std sp kp S n) rep


end SelfNormalized.WildCube.Dense
end
end

/-! ## Exponential dimension and a bound for all dimensions -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}

theorem gaussian_exponential (h:matching ν B) (hp:0<η) (hu:η<1/2) (kp:0<κ) (ku:κ≤K) :
    ∃C:ℝ, 0<C ∧ ∀ γ:ℝ, 0<γ → ∀ᶠ n : ℕ in atTop,
      let p := gaussianDimension γ n
      letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
      ∀ (P:RowLaw p) (A:Mat p), Representation P A →
      standardRows P → spectralBounds P κ K →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*target n p := by
  obtain ⟨C,cp,H⟩:= gaussian_coverage h hp hu kp ku
  refine ⟨C,cp,?_⟩
  intro γ gp
  have a:=slope_pos B
  filter_upwards [large_log gp (3/slope B),eventually_ge_atTop 1] with n g hn
  let p := gaussianDimension γ n
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm _ (slope B)] at g
  exact H n p g

/-- This is the numerical variance cost when the lower threshold on p
is dropped. The second term becomes dispensable above the stated polynomial threshold. -/
def adjusted (B:ℝ) (n p:ℕ) :=
  max (target n p) (exp (-(slope B * log p)/3))

theorem gaussian_all (h:matching ν B) (hp:0<η) (hu:η<1/2) (kp:0<κ) (ku:κ≤K) :
    ∃C:ℝ, 0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p],
      ∀ (P:RowLaw p) (A:Mat p), Representation P A →
      standardRows P → spectralBounds P κ K →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*adjusted B n p := by
  obtain ⟨C,S,cp,_,H⟩:=dense_quadratic (gaussian_parameters h hp hu kp ku)
  refine ⟨C,cp,?_⟩
  intro n p _ _ P A rep std sp
  apply H n p P A _ (gaussian_data rep std sp kp S n) rep (le_max_left ..)
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (le_max_right ..) 3)
  rw [decay,exponent,sq,←exp_add,←exp_nat_mul]
  apply le_of_eq;congr 1;norm_num;ring

end SelfNormalized.WildCube.Dense
end
end

/-! ## Refreshing one coordinate with independent noise -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open WildEndpoint WildEndpoint.Independent
variable {b ρ M s m : ℝ}

def refresh (j:Fin p) (s:ℝ) (x:Vec p) (r:ℝ) (y:Vec p) : Vec p :=
  Function.update x j (r+sqrt s*y j)

/-- A coordinate may be refreshed by independent noise. The other coordinates
and the shift need not be independent. Only the j-th margin of Q is used.
The representation is allowed to vary with j. -/
def Refreshable (P:RowLaw p) (s b ρ:ℝ) : Prop :=
  ∀ j:Fin p, ∃ (μ:Measure (Vec p × Vec p)) (Q:RowLaw p)
    (X:Vec p × Vec p → Vec p) (r:Vec p × Vec p → ℝ),
    IsProbabilityMeasure μ ∧ MeasurePreserving X μ (P:Measure (Vec p)) ∧
    Integrable (fun z=>r z^2) μ ∧ (∫z,r z^2 ∂μ) ≤ 1 ∧
    projectedGap Q 1 b ρ ∧
    MeasurePreserving (fun w=>refresh j s (X w.1) (r w.1) w.2)
      (μ.prod (Q:Measure (Vec p))) (P:Measure (Vec p))

def largeCut (m s b : ℝ) := sqrt ((2*s+1+16/m)*b^2)/s

theorem refresh_freq (mp:0<m) (sp:0<s) (u v r:ℝ)
    (hi: (largeCut m s b)^2 ≤ u^2+v^2) (small:m*r^2<2) :
    b^2 ≤ (sqrt s*(u+2*v*r))^2+(s*v)^2 := by
  by_contra! low
  unfold largeCut at hi
  rw [div_pow,sq_sqrt (by positivity),div_le_iff₀ (sq_pos_of_pos sp)] at hi
  rw [mul_pow,sq_sqrt sp.le] at low
  have vl:s^2*v^2<b^2 := by
    rw [mul_pow] at low
    linarith only [low,mul_nonneg sp.le (sq_nonneg (u+2*v*r))]
  have z : 8*s^2*v^2*r^2 ≤ 16/m*b^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ mp]
    linarith only [mul_le_mul_of_nonneg_right small.le
      (show 0≤s^2*v^2 by positivity),vl]
  linarith only [hi,z,vl,mul_nonneg (sq_nonneg s) (sq_nonneg (u+4*v*r)),
    mul_lt_mul_of_pos_left low sp, mul_nonneg sp.le (sq_nonneg (s*v))]

theorem conditional_refresh (Q:RowLaw p) (gap:projectedGap Q 1 b ρ)
    (t:Index p→ℝ) (j:Fin p) (x:Vec p) (r:ℝ) (sp:0<s) (mp:0<m)
    (hx:x∈highSet t j (largeCut m s b)) (small:m*r^2<2) :
    ‖∫ y, phase t (refresh j s x r y) ∂(Q:Measure (Vec p))‖ ≤ ρ := by
  let a:=Independent.slope t j x
  let d:=Independent.curve t j
  let u:Vec p:=fun _=>sqrt s*(a+2*d*r)
  let v:Vec p:=fun _=>s*d
  have g:=gap {j} (Finset.singleton_nonempty _) (by simp) u v
    (by rw [Finset.sum_singleton];exact refresh_freq mp sp a d r hx small)
  simp only [Finset.sum_singleton] at g
  obtain ⟨c,h⟩ := update_phase t j x
  have eq (y:Vec p) : phase t (refresh j s x r y) =
      Complex.exp (((c+a*r+d*(r^2-1)+s*d:ℝ):ℂ)*Complex.I) *
        Complex.exp (Complex.I * ((u j*y j+v j*((y j)^2-1):ℝ):ℂ)) := by
    have w:full t (refresh j s x r y)=
        c+a*r+d*(r^2-1)+s*d+(u j*y j+v j*((y j)^2-1)):=by
      unfold refresh
      rw [h (fun _=>r+sqrt s*y j)]
      dsimp only [u,v,a,d]
      linear_combination (Independent.curve t j*(y j)^2)*sq_sqrt sp.le
    unfold phase
    rw [←Complex.exp_add,w]
    congr 1;push_cast;ring
  simp_rw [eq]
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact g

end SelfNormalized.WildCube.Dense
end
end

/-! ## Mixed quadratic terms in fixed dimension -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open WildEndpoint WildEndpoint.Independent
variable {b ρ M s m : ℝ}

def refreshGap (p:ℕ) (M κ ρ:ℝ) := 1-(1-ρ)*(tailMass p M κ/2)

theorem lift_refresh [NeZero p] (mp:0≤M) (kp:0<κ) (sp:0<s) (ru:ρ<1) (P:RowLaw p)
    (rf:Refreshable P s b ρ) (std:standardRows P) (mom:momentBound P 4 M)
    (spec:spectralBounds P κ K) :
    liftGap P 2 (cutoffFreq p κ (largeCut (tailMass p M κ) s b)) (refreshGap p M κ ρ) := by
  classical
  intro t high
  obtain ⟨j,jp⟩:=large_mass mp kp P std mom spec t high
  obtain ⟨μ,Q,X,r,mi,hx,ri,rb,gap,ref⟩:=rf j
  let m:=tailMass p M κ
  have mp' : 0<m:=mass_p p mp kp
  let S:=X ⁻¹' highSet t j (largeCut m s b)
  have ms:MeasurableSet S:=(high_m ..).preimage hx.measurable
  have lo : m ≤ μ.real S := jp.trans_eq
    (congrArg ENNReal.toReal (hx.measure_preimage (high_m ..).nullMeasurableSet)).symm
  let f := fun w:(Vec p × Vec p) × Vec p => phase t (refresh j s (X w.1) (r w.1) w.2)
  have mf:Measurable f:=(pm _).comp ref.measurable
  have bnd (x):‖f x‖≤1:=(pu ..).le
  let N:Measure (Vec p):=Q
  haveI:IsProbabilityMeasure N:=Q.2
  have fi:Integrable f (μ.prod N) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ bnd)
  have e : (∫x,phase t x ∂(P:Measure (Vec p)))=∫x,∫y,f (x,y) ∂N ∂μ := by
    have w:=integral_map (μ:=μ.prod (Q:Measure (Vec p))) ref.measurable.aemeasurable (pm t).aestronglyMeasurable
    rw [ref.map_eq] at w
    exact w.trans (integral_prod f fi)
  change ‖∫x,phase t x ∂(P:Measure (Vec p))‖≤_
  rw [e]
  let c:=(1-ρ)*(m/2)
  have up : 0≤1-ρ:=by linarith
  have cp:0≤c:=by unfold c;positivity
  have bound (x:Vec p × Vec p) :
      ‖∫y,f (x,y) ∂N‖≤1-S.indicator (fun _ => 1-ρ) x+c*r x^2 := by
    have u:‖∫y,f (x,y) ∂N‖≤1:=
      norm_integral_le_of_norm_le_const (ae_of_all _ (fun y=>bnd (x,y))) |>.trans (by simp)
    by_cases hs:x∈S
    · rw [indicator_of_mem hs,sub_sub_cancel]
      by_cases small:m*r x^2<2
      · apply (conditional_refresh Q gap t j (X x) (r x) sp mp' hs small).trans
        exact le_add_of_nonneg_right (mul_nonneg cp (sq_nonneg _))
      unfold c
      linarith only [u,mul_le_mul_of_nonneg_left (le_of_not_gt small) up]
    rw [indicator_of_not_mem hs,sub_zero]
    exact u.trans (le_add_of_nonneg_right (mul_nonneg cp (sq_nonneg _)))
  have hi := (integrable_const (μ:=μ) (1-ρ)).indicator ms
  have q := integral_mono fi.integral_prod_left.norm
    (((integrable_const (1:ℝ)).sub hi).add (ri.const_mul c)) bound
  apply (norm_integral_le_integral_norm _).trans (q.trans _)
  simp only [Pi.sub_apply,Pi.add_apply]
  have ii: Integrable (fun x=>1-S.indicator (fun _=>1-ρ) x) μ:= (integrable_const (1:ℝ)).sub hi
  rw [integral_add ii (ri.const_mul c),integral_const_mul,
      integral_sub (integrable_const _) hi,integral_const,measureReal_univ_eq_one,
      one_smul,integral_indicator ms,setIntegral_const,smul_eq_mul]
  change _ ≤ 1-c
  have z:=mul_le_mul_of_nonneg_left rb cp
  unfold c at *
  linarith only [z,mul_le_mul_of_nonneg_right lo up]

theorem fixed_refresh (p:ℕ) [NeZero p] (h:matching ν B) (hp:0<η) (hu:η≤1/2)
    (mp:0≤M) (kp:0<κ) (Kp:0<K) (sp:0<s) (ru:ρ<1) (b:ℝ) :
    ∃ C:ℝ, 0<C ∧ ∀ (n:ℕ) [NeZero n] (P:RowLaw p), Refreshable P s b ρ →
      standardRows P → momentBound P 4 M → spectralBounds P κ K →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/n := by
  have cp:0<cutoffFreq p κ (largeCut (tailMass p M κ) s b):=by unfold cutoffFreq;positivity
  have r1:refreshGap p M κ ρ<1:=sub_lt_self 1
    (mul_pos (sub_pos.mpr ru) (half_pos (mass_p _ mp kp)))
  obtain ⟨C,pos,H⟩:=fixed_lift p h hp hu mp kp Kp cp r1
  exact ⟨C,pos,fun n _ P rf std mom spec=>H n P std mom spec (lift_refresh mp kp sp ru P rf std mom spec)⟩

end SelfNormalized.WildCube.Dense
end
end

/-! ## Independent additive noise and the fixed-dimensional Gaussian result -/

section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Matrix ENNReal Topology
noncomputable section
namespace SelfNormalized.WildCube.Dense
open Experiments Specification PositiveScalar Gaussian Concentration
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η κ K : ℝ}
open WildEndpoint WildEndpoint.Independent
variable {b ρ M s m : ℝ}

/-- Independent coordinate noise may be added to any latent row, with
no restriction on the dependence between the latent coordinates. -/
theorem convolution_refresh (P Q:RowLaw p) (μ:Measure (Vec p)) [IsProbabilityMeasure μ]
    (f:Vec p→Vec p) (pr:productRow Q) (gap:projectedGap Q 1 b ρ)
    (q:∀j, Integrable (fun x=>f x j^2) μ ∧ (∫x,f x j^2 ∂μ) ≤ 1)
    (push:MeasurePreserving (fun w:Vec p × Vec p=>f w.1+sqrt s • w.2)
      (μ.prod (Q:Measure (Vec p))) (P:Measure (Vec p))) : Refreshable P s b ρ := by
  intro j
  let N:Measure (Vec p):=Q
  haveI : IsProbabilityMeasure N:=Q.2
  refine ⟨μ.prod N,Q,_,(fun x=>f x.1 j),inferInstance,push,?_,?_,gap,?_⟩
  · simpa only [mul_one] using (q j).1.mul_prod (integrable_const (μ:=N) (1:ℝ))
  · have a:=integral_fun_fst (μ:=μ) (ν:=N) (fun x=>f x j^2)
    rw [measureReal_univ_eq_one,one_smul] at a
    exact a.trans_le (q j).2
  · have law:=push.comp (((MeasurePreserving.id μ).prod (swap_preserve Q pr j)).comp
      (measurePreserving_prodAssoc μ N N))
    convert law using 1
    ext w i
    by_cases h:i=j
    · subst i
      simp [refresh,swapOne]
      rfl
    · simp [h,refresh,swapOne]
      rfl

theorem gaussian_refresh {P:RowLaw p} {A:Mat p} (rep:Representation P A)
    (std:standardRows P) (sp:spectralBounds P κ K) (kp:0<κ) :
    Refreshable P κ 1 baseGap := by
  obtain ⟨C,dec⟩:=GrowingGaussian.exists_residual_factor A (κ:=κ) (fun x=>(form rep sp x).1)
  have pr:productRow (gaussianRows p) := ⟨fun _=>⟨normalRef,inferInstance⟩,rfl⟩
  have gap:projectedGap (gaussianRows p) 1 1 baseGap := by
    intro J ne card u v sz
    rw [Replica.phase_norm]
    exact gaussian_gap J ne u v (by simpa only [one_pow] using sz)
  apply convolution_refresh P (gaussianRows p) (iidNormal p) C.mulVec pr gap _ (noise_split rep dec kp)
  intro i
  have e:=noise_integral rep std dec kp {i} (fun _=>1)
  simpa [cross,energy] using e

theorem gaussian_fixed (p:ℕ) [NeZero p] (h:matching ν B)
    (hp:0<η) (hu:η≤1/2) (kp:0<κ) (ku:κ≤K) :
    ∃ C:ℝ, 0<C ∧ ∀ (n:ℕ) [NeZero n] (P:RowLaw p) (A:Mat p), Representation P A →
      standardRows P → spectralBounds P κ K →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C/n := by
  obtain ⟨C,cp,H⟩:=fixed_refresh p h hp hu (by norm_num: (0:ℝ)≤3) kp
    (kp.trans_le ku) kp base_lt 1
  refine ⟨C,cp,?_⟩
  intro n _ P A rep std sp
  exact H n P (gaussian_refresh rep std sp kp) std (gaussian_fourth rep std) sp

end SelfNormalized.WildCube.Dense
end
end
