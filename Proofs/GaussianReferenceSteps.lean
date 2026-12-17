import GaussianReferenceProbability
import RowExperiment
open MeasureTheory Real Set Finset Function
open scoped BigOperators ContDiff NNReal
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalThird ProjectedSandwich BootstrapInterpolation CubeDensityChart SignedProjection ShiftedInversion
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][MeasurableSpace Θ][BorelSpace Θ][SecondCountableTopology Θ]

def attach {p:ℕ}(ν:Measure (Vec p))(v:Θ):Measure (Vec p×Θ):=ν.map (fun y=>(y,v))
instance attach_prob {p:ℕ}(ν:Measure (Vec p))[IsProbabilityMeasure ν](v:Θ):IsProbabilityMeasure (attach ν v):=
    isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

/-- In a reference block every row carries exactly the same nuisance mark.
The product experiment therefore reduces exactly to its numerator sum law. -/
theorem deterministic_mark_block {p:ℕ}(m:ℕ)(ν:Measure (Vec p))[IsProbabilityMeasure ν](v:Θ)
    (U:Set (Vec p×Θ))(me:MeasurableSet U)(s:Vec p×Θ):
    ((step (attach ν v))^[m] (indicatorTest U me)).value s=
      (sums ν m).real {z|(s.1+z,s.2+m • v)∈U}:=by
  let embed:=fun z:Vec p=>(z,v)
  have em:Measurable embed:=measurable_id.prodMk measurable_const
  let φ:=fun y:Fin m→Vec p=>fun i=>embed (y i)
  have mp:MeasurePreserving φ (Measure.pi (fun _:Fin m=>ν)) (Measure.pi (fun _:Fin m=>attach ν v)):=by
    apply measurePreserving_pi;intro i;exact ⟨em,rfl⟩
  let W: Set (Fin m→Vec p×Θ):={x|s+∑i,x i∈U}
  have mw:MeasurableSet W:=me.preimage (by fun_prop)
  let V:Set (Vec p):={z|(s.1+z,s.2+m • v)∈U}
  have mv:MeasurableSet V:=me.preimage (by fun_prop)
  have se:φ ⁻¹'W=(fun y:Fin m→Vec p=>∑i,y i) ⁻¹'V:=by
    ext y
    have z:(∑i:Fin m,embed (y i))=(∑i,y i,m • v):=by
      change (∑i:Fin m,(y i,v))=_
      ext1
      · change (AddMonoidHom.fst (Vec p) Θ) (∑i:Fin m,(y i,v))=_
        rw [map_sum];rfl
      · change (AddMonoidHom.snd (Vec p) Θ) (∑i:Fin m,(y i,v))=_
        rw [map_sum];simp
    change (s+∑i,embed (y i)∈U)↔_
    rw [z];rfl
  have mass:=congrArg ENNReal.toReal (mp.measure_preimage mw.nullMeasurableSet)
  rw [iid_event]
  change (Measure.pi (fun _:Fin m=>attach ν v)).real W=(sums ν m).real V
  rw [sums,map_measureReal_apply (by fun_prop) mv,←se];exact mass.symm

/-- Actual row law at the Gaussian reference, with numerator z times V times
a standard normal and fixed higher marks. -/
def markedNormal {p:ℕ}(z:ℝ)(V:Mat p)(v:Θ):Measure (Vec p×Θ):=
  attach ((freq p).map (fun y=>z • V.mulVec y)) v
private theorem linear_meas {p:ℕ}(V:Mat p):Measurable V.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
instance markedNormal_prob {p:ℕ}(z:ℝ)(V:Mat p)(v:Θ):IsProbabilityMeasure (markedNormal z V v):=by
  haveI:IsProbabilityMeasure ((freq p).map (fun y=>z • V.mulVec y)):=isProbabilityMeasure_map ((linear_meas V).const_smul z).aemeasurable
  unfold markedNormal;infer_instance

theorem exact_marked_normal {p:ℕ}(m:ℕ)(z:ℝ)(mz:(m:ℝ)*z^2=1)(V:Mat p)(v:Θ)
    (U:Set (Vec p×Θ))(me:MeasurableSet U)(s:Vec p×Θ):
    ((step (markedNormal z V v))^[m] (indicatorTest U me)).value s=
      (factorLaw V).real {y|(s.1+y,s.2+m • v)∈U}:=by
  let ν:=(freq p).map (fun y=>z • V.mulVec y)
  haveI:IsProbabilityMeasure ν:=isProbabilityMeasure_map ((linear_meas V).const_smul z).aemeasurable
  have e:=deterministic_mark_block m ν v U me s
  simpa only [ν,gaussian_sums_exact V m z mz] using e

variable [CompleteSpace Θ][ProperSpace Θ]
/-- The pure Gaussian branch of the translated fitted-indicator continuation.
The deterministic reference marks are added in the same physical coordinates
as the full row experiment. The approximation error is identically zero. -/
theorem gaussian_majority_subface (p r:ℕ)(rp:1≤r){B l:ℝ}(bp:0≤B)(lp:0<l)
    (g:Vec p×Θ→Vec p)(gs:ContDiff ℝ (r+1:ℕ) g)
    (L:ℝ≥0)(gl:LipschitzWith L g)(M R δ:ℝ)(mp:0≤M)(dp:0<δ)
    (gb:∀x,‖g x‖≤M)(gc:∀x,R<‖x‖→g x=0)(small:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ,∀(V H:Mat p),H*(V*V.transpose)=1→entriesNorm H≤B→
      (∀x:Vec p,l*‖x‖^2≤GaussianOrthant.bil H x x)→
      ∀(U:Set (Vec p)),MeasurableSet U→∀(m:ℕ)(z:ℝ),(m:ℝ)*z^2=1→
      ∀(v:Θ)(h:ℝ),|h|≤δ→|h|≤1→∀a:Vec p×Θ,
      let A:Set (Vec p×Θ):={w|w.1-g (a+(h • w.1,w.2))∈U}
      ∀ma:MeasurableSet A, RegularApprox r 0 K ((step (markedNormal z V v))^[m] (indicatorTest A ma)):=by
  let X:=Vec p×Θ
  obtain ⟨K,prob⟩:=gaussian_translated_probability (S:=X) p r rp bp lp g gs L gl M R δ mp dp gb gc small
  refine ⟨K,?_⟩
  intro V H iv hb pos U mu m z mz v h hh h1 a A ma
  let T:X→L[ℝ]Vec p:=ContinuousLinearMap.fst ℝ _ _
  have tn:‖T‖≤1:=T.opNorm_le_bound zero_le_one (fun x=>by change ‖x.1‖≤1*max ‖x.1‖ ‖x.2‖;rw [one_mul];exact le_max_left ..)
  let F: (Vec p×X)→L[ℝ](Vec p×Θ):=(h • ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have fn:‖F‖≤1:=by
    apply F.opNorm_le_bound zero_le_one;intro q
    change max ‖h • q.1‖ ‖q.2.2‖≤1*‖q‖
    simp only [norm_smul,Real.norm_eq_abs,one_mul,Prod.norm_def]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_right ..))
  have fs(y:Vec p):F (y,0)=(h • y,0):=rfl
  let b:=a+(0,m • v)
  obtain ⟨_,reg,jet⟩:=prob V H iv hb pos U mu h hh b T tn F fn fs
  let f:Test X:=(step (markedNormal z V v))^[m] (indicatorTest A ma)
  have eq:f.value=fun s=>(factorLaw V).real ((fun y=>(y+T s)-g (b+F (y+T s,s))) ⁻¹' U):=by
    funext s
    change ((step (markedNormal z V v))^[m] (indicatorTest A ma)).value s=_
    rw [exact_marked_normal m z mz V v A ma]
    congr 1;ext y
    change s.1+y-g (a+(h • (s.1+y),s.2+m • v))∈U ↔ y+s.1-g ((a+(0,m • v))+(h • (y+s.1),s.2))∈U
    rw [add_comm y s.1];simp [Prod.mk_add_mk,add_assoc,add_comm,add_left_comm]
  apply exact_regular_approx (s:=f)
  · rwa [eq]
  · rw [eq];exact jet
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.gaussian_majority_subface
