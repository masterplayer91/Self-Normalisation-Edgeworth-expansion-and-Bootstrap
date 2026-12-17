import FixedTangentOrthant
import FixedAssembly
open MeasureTheory Set Real Filter
open scoped BigOperators Topology symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments EndpointVariance ProjectedSandwich FixedRectangle

def nativeSample {n p:ℕ} (t:Vec p) (x:Rows n p):Vec p:=fun j=>
  ∑i,tangentVector (fun l=>((sqrt n)⁻¹*(1+t l))⁻¹) t (sqrt n)⁻¹ (x i) j

def rawScalar {n:ℕ} (s:Bool) (t:ℝ):Set (Fin n→ℝ):=
  {x|WildFourier.face s t (Deletion.root x)}

def nativeScalar {n:ℕ} (s:Bool) (t:ℝ):Set (Fin n→ℝ):=
  {x|WildFourier.face s t (∑i,let r:=(sqrt n)⁻¹
                            let u:=truncate ((r*(1+t))⁻¹) (x i)
                            r*(u-t*r/2*(u^2-1)))}

theorem nativeScalarMeas {n} (s:Bool) (t:ℝ):MeasurableSet (nativeScalar (n:=n) s t):=by
  let r:=(sqrt n)⁻¹
  let τ:=(r*(1+t))⁻¹
  have u(i:Fin n):Measurable (fun x:Fin n→ℝ=>truncate τ (x i)):=
    (measurable_pi_apply i).ite (measurableSet_le (measurable_pi_apply i).abs measurable_const) measurable_const
  have mh:Measurable (fun x:Fin n→ℝ=>∑i,r*(truncate τ (x i)-t*r/2*((truncate τ (x i))^2-1))):=by fun_prop
  cases s
  · exact measurableSet_le measurable_const mh
  · exact measurableSet_lt measurable_const mh

theorem rawScalarMeas {n} (s:Bool) (t:ℝ):MeasurableSet (rawScalar (n:=n) s t):=by
  cases s
  · exact measurableSet_le measurable_const Deletion.measurable_root
  · exact measurableSet_lt measurable_const Deletion.measurable_root

theorem abs_mass_le_cross {Ω} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ] (S T:Set Ω):
    |μ.real S-μ.real T|≤μ.real (S ∆ T) :=by
  have bd(S T:Set Ω):μ.real S≤μ.real T+μ.real (S ∆ T):=by
    apply (measureReal_mono (μ:=μ) (show S⊆T∪(S ∆ T) from (fun x hx=>by by_cases h:x∈T;exact Or.inl h;exact Or.inr (Or.inl ⟨hx,h⟩)))).trans
    exact measureReal_union_le ..
  have l:=bd T S;rw [symmDiff_comm T S] at l
  exact abs_sub_le_iff.mpr ⟨by linarith [bd S T],by linarith⟩

/-- Finite-p orthant comparison from the symmetric difference of literally
the two scalar decisions on their common iid coordinate sample. No component
independence and no atom-free assumption are used. -/
theorem coordinate_crossings {p n:ℕ} (P:RowLaw p) (s:Fin p→Bool) (t:Vec p) :
    let μ:=Measure.pi fun _:Fin n=>(P:Measure (Vec p))
    μ.real ({x|(fun j=>component x j)∈event s t} ∆ {x|nativeSample t x∈event s t})≤
      ∑j,(Measure.pi fun _:Fin n=>(P:Measure (Vec p)).map (fun y=>y j)).real
        (rawScalar (s j) (t j) ∆ nativeScalar (s j) (t j)) :=by
  intro μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let E(j:Fin p):=rawScalar (n:=n) (s j) (t j) ∆ nativeScalar (s j) (t j)
  let Z(j:Fin p):Set (Rows n p):=(fun x i=>x i j)⁻¹' E j
  have pres(j:Fin p):μ.real (Z j)=(Measure.pi fun _:Fin n=>(P:Measure (Vec p)).map (fun y=>y j)).real (E j):=
    (measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) _ (fun _=>(measurable_pi_apply j).measurePreserving _)).measureReal_preimage
      ((rawScalarMeas _ _).symmDiff (nativeScalarMeas _ _)).nullMeasurableSet
  have sub:({x:Rows n p|(fun j=>component x j)∈event s t} ∆ {x|nativeSample t x∈event s t})⊆⋃i,Z i:=by
    intro x cx;by_contra! no
    have ev(i:Fin p):WildFourier.face (s i) (t i) (component x i) ↔ WildFourier.face (s i) (t i) (nativeSample t x i):=by
      have ni:x∉Z i:=fun hi=>no (mem_iUnion.mpr ⟨i,hi⟩)
      constructor
      · intro yes;by_contra bad;exact ni (Or.inl ⟨yes,bad⟩)
      · intro yes;by_contra bad;exact ni (Or.inr ⟨yes,bad⟩)
    rcases cx with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact hb (fun i=>(ev i).mp (ha i))
    · exact ha (fun i=>(ev i).mpr (hb i))
  exact (measureReal_mono (μ:=μ) sub).trans ((measureReal_iUnion_fintype_le _).trans_eq (Finset.sum_congr rfl fun i _=>pres i))

/-- The logarithmic cut used solely for discarding the outer orthant is inside
the polynomial Fourier and adaptive tangent windows. -/
theorem eventual_fixedHeight {M:ℝ}(m0:0≤M) :
    ∀ᶠ n:ℕ in atTop,1+fixedHeight M n≤(n:ℝ)^(1/64:ℝ) :=by
  let c:=CoarseSample.endpointDecay M
  have cp:0<c:=CoarseSample.endpointDecay_pos m0
  have lg:=((isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/64)).comp_tendsto tendsto_natCast_atTop_atTop).bound (by norm_num:(0:ℝ)<1)
  have grow:=((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 4 (8/c))
  filter_upwards [lg,grow,eventually_ge_atTop 1] with n l h n1
  let U:=(n:ℝ)^(1/64:ℝ)
  have u4:4≤U:=(le_max_left ..).trans h
  have cu:8≤U*c:=(div_le_iff₀ cp).mp ((le_max_right ..).trans h)
  have np:0≤(n:ℝ):=Nat.cast_nonneg _
  have u0:0≤U:=by linarith
  have log0:0≤log (n:ℝ):=log_nonneg (by exact_mod_cast n1)
  have lp: log (n:ℝ)≤U:=by simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg log0,abs_of_nonneg (rpow_nonneg np _),one_mul] using l
  have D : (1+log (n:ℝ))/c≤(U-1)^2:=by
    apply (div_le_iff₀ cp).mpr
    have quad: U^2/4≤(U-1)^2:=by nlinarith only [u4,mul_nonneg (show 0≤U-2 by linarith) (show 0≤3*U-2 by linarith)]
    nlinarith only [lp,mul_le_mul_of_nonneg_right quad cp.le,mul_le_mul_of_nonneg_left cu u0,u4]
  have last:fixedHeight M n≤U-1:=(sqrt_le_iff).mpr ⟨by linarith,D⟩
  linarith

end SelfNormalized.FixedDimension
