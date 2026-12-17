import JitterEnergy
import RowJitterGap
open MeasureTheory Real Set
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalJitterRoot
open Experiments Specification EmpiricalRankEvents PolynomialJitter
variable {n p:ℕ}[NeZero p]

/-- De-jittering bound for a central or tail window at an arbitrary deterministic face
of either maximum. Its probability is computed on the actual original iid array.
A point mass is the case delta=0. The parent can be purely discrete. -/
theorem window_transfer (hn:0<n)(μ ν:Measure (Vec p))[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (s:Target){b ρ σ D:ℝ}(bp:0<b)(r0:0≤ρ)(ru:ρ<1)(sp:0≤σ)
    (bounded:∀ᵐ z ∂ν,‖z‖≤D)(gap:∀j:Fin p,‖∫x,uniph b (x j) ∂μ‖≤ρ)
    (t δ:ℝ):
    let A:=sqrt ((n:ℝ)*(1-ρ))/b
    let W:=2*n*(σ*D)/A
    (Measure.pi (fun _:Fin n=>μ)).real {x:Rows n p| |maximum s x-t|≤δ} ≤
      (Measure.pi (fun _:Fin n=>rowJitter μ ν σ)).real {x:Rows n p| |maximum s x-t|≤δ+W}+
        p*exp (-(n:ℝ)*((1-ρ)/2)^2/16):=by
  letI : NeZero n:=⟨hn.ne'⟩
  intro A W
  have ap:0<A:=by dsimp [A];exact div_pos (sqrt_pos.2 (mul_pos (by exact_mod_cast hn) (sub_pos.mpr ru))) bp
  have dp:0≤D:=by obtain ⟨z,h⟩:=bounded.exists;exact (norm_nonneg z).trans h
  let Ω:=Fin n→Vec p×Vec p
  let ωLaw:=Measure.pi (fun _:Fin n=>μ.prod ν)
  let X:=fun (w:Ω) (i:Fin n)=>(w i).1
  let Y:=fun (w:Ω) (i:Fin n)=>(w i).1+σ • (w i).2
  have px:MeasurePreserving X ωLaw (Measure.pi fun _:Fin n=>μ):=by
    apply measurePreserving_pi;intro i;exact ⟨measurable_fst,by simp⟩
  have py:MeasurePreserving Y ωLaw (Measure.pi fun _:Fin n=>rowJitter μ ν σ):=by
    exact measurePreserving_pi (fun _:Fin n=>μ.prod ν) (fun _:Fin n=>rowJitter μ ν σ) (f:=fun (_:Fin n) (z:Vec p×Vec p)=>z.1+σ • z.2) (fun _=>⟨by fun_prop,rfl⟩)
  have single:∀ᵐ z ∂μ.prod ν, ‖z.2‖≤D:=(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae bounded
  have good:∀ᵐ w ∂ωLaw,∀i:Fin n,‖(w i).2‖≤D:=Filter.eventually_all.mpr (fun i=>(Measure.tendsto_eval_ae_ae (μ:=fun _:Fin n=>μ.prod ν) (i:=i)).eventually single)
  let E:={x:Rows n p| |maximum s x-t|≤δ}
  let J:={x:Rows n p| |maximum s x-t|≤δ+W}
  let bad:={x:Rows n p|∃j:Fin p,columnNorm x j≤A}
  have eb:MeasurableSet bad:=by
    have eq:bad=⋃j:Fin p,{x:Rows n p|columnNorm x j≤A}:=by ext;simp [bad]
    rw [eq];apply MeasurableSet.iUnion;intro j;apply measurableSet_le _ measurable_const;unfold columnNorm;fun_prop
  have ej:MeasurableSet J:=measurableSet_le ((maximum_measurable s).sub measurable_const).abs measurable_const
  have ee:MeasurableSet E:=measurableSet_le ((maximum_measurable s).sub measurable_const).abs measurable_const
  have aex: ∀ᵐ w ∂ωLaw,w∈(X ⁻¹' E) → w∈(Y ⁻¹' J)∪(X ⁻¹' bad):=by
    filter_upwards [good] with w wgood
    intro he
    by_cases q:X w∈bad
    · exact Or.inr q
    apply Or.inl
    have low(j:Fin p):A≤columnNorm (X w) j:=by
      exact le_of_lt (lt_of_not_ge (fun h=>q ⟨j,h⟩))
    have dst(i:Fin n)(j:Fin p):|(X w i j)-(Y w i j)|≤σ*D:=by
      change |(w i).1 j-((w i).1 j+σ*(w i).2 j)|≤_
      rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg sp]
      exact mul_le_mul_of_nonneg_left ((show |(w i).2 j|≤‖(w i).2‖ from by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (w i).2 j)).trans (wgood i)) sp
    have jump:=maximum_stable s (X w) (Y w) (mul_nonneg sp dp) ap low dst
    have obs:|maximum s (X w)-t|≤δ:=he
    change |maximum s (Y w)-t|≤δ+W
    have tri:=abs_sub_le (maximum s (Y w)) (maximum s (X w)) t
    rw [abs_sub_comm (maximum s (Y w)) (maximum s (X w))] at tri
    linarith only [tri,obs,jump]
  have ht:=ENNReal.toReal_mono (measure_ne_top ωLaw _) (measure_mono_ae aex)
  change ωLaw.real (X ⁻¹' E)≤ωLaw.real (Y ⁻¹' J∪X ⁻¹' bad) at ht
  have h:=ht.trans (measureReal_union_le _ _)
  have pre (Z:Ω→Rows n p)(L:Measure (Rows n p))(mp:MeasurePreserving Z ωLaw L)(S:Set (Rows n p))(ss:MeasurableSet S):
      ωLaw.real (Z ⁻¹' S)=L.real S:=congrArg ENNReal.toReal (mp.measure_preimage ss.nullMeasurableSet)
  rw [pre _ _ px _ ee,pre _ _ py _ ej,pre _ _ px _ eb] at h
  exact h.trans (add_le_add_left (bad_energy μ n bp r0 ru gap) _)

end SelfNormalized.EmpiricalJitterRoot
#print axioms SelfNormalized.EmpiricalJitterRoot.window_transfer
