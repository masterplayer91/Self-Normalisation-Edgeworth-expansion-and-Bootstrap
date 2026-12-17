import EmpiricalMixtureLower
import Mathlib.LinearAlgebra.Vandermonde
open Real Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.PowerSumDensity
open Occupancy
abbrev V (d:ℕ):=Fin d→ℝ
def sums {d:ℕ}(x:V d)(j:Fin d):ℝ:=∑i,x i^(j.val+1)
theorem ac (d:ℕ):gaussianColumn d≪(volume:Measure (V d)):=by
 induction d with
 | zero=>
   have eq:gaussianColumn 0=(volume:Measure (V 0)):=by
     apply Measure.pi_eq;intro s _
     simp [volume_pi_pi]
   rw [eq]
 | succ d ih=>
   let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
   have a:=measurePreserving_piFinSuccAbove (fun _:Fin (d+1)=>N01) 0
   have b:=volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
   have eq₁:Measure.map E.symm (N01.prod (gaussianColumn d))=gaussianColumn (d+1):=(a.symm _).map_eq
   have eq₂:Measure.map E.symm ((volume:Measure ℝ).prod (volume:Measure (V d)))=volume:=(b.symm _).map_eq
   rw [←eq₁,←eq₂]
   exact ((gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero).prod ih).map E.symm.measurable

theorem regular {d:ℕ}:∀ᵐ x:V d ∂gaussianColumn d,Function.Injective x:=by
 apply (ac d).ae_le
 have H(i j:Fin d):∀ᵐ x:V d ∂volume,x i=x j→i=j:=by
   by_cases h:i=j
   · exact ae_of_all _ fun _ _=>h
   let L:V d→ₗ[ℝ]ℝ:=(ContinuousLinearMap.proj i : V d→L[ℝ]ℝ).toLinearMap-(ContinuousLinearMap.proj j : V d→L[ℝ]ℝ).toLinearMap
   have proper:LinearMap.ker L≠⊤:=by
     intro z
     have e:Pi.single i (1:ℝ)∈LinearMap.ker L:=by rw [z];trivial
     change ((Pi.single i (1:ℝ):V d) i)-((Pi.single i (1:ℝ):V d) j)=(0:ℝ) at e
     simp [Pi.single_eq_of_ne (Ne.symm h)] at e
   have m:=Measure.addHaar_submodule (volume:Measure (V d)) _ proper
   have E:∀ᵐ x:V d ∂volume,x∉LinearMap.ker L:=by simpa only [ae_iff,Classical.not_not,Set.setOf_mem_eq] using m
   filter_upwards [E] with x hx
   intro e;exact (hx (show x∈LinearMap.ker L from sub_eq_zero.mpr e)).elim
 filter_upwards [ae_all_iff.mpr (fun i=>ae_all_iff.mpr (H i))] with x hx
 exact fun i j h=>hx i j h

theorem deriv {d:ℕ}(x:V d)(reg:Function.Injective x):
 ∃ e:V d≃L[ℝ]V d,HasStrictFDerivAt sums (e:V d→L[ℝ]V d) x:=by
 let proj(i:Fin d):V d→L[ℝ]ℝ:=ContinuousLinearMap.proj i
 let D(j:Fin d):V d→L[ℝ]ℝ:=∑i,(((j.val+1:ℕ):ℝ)*x i^j.val) • proj i
 let M:=ContinuousLinearMap.pi D
 have df:HasStrictFDerivAt sums M x:=by
   apply hasStrictFDerivAt_pi.mpr;intro j
   apply HasStrictFDerivAt.sum
   intro i _
   simpa [proj,Function.comp_def] using (hasStrictDerivAt_pow (j.val+1) (x i)).comp_hasStrictFDerivAt x (proj i).hasStrictFDerivAt
 have inj:Function.Injective M:=by
   apply (LinearMap.ker_eq_bot (f:=M.toLinearMap)).mp
   apply LinearMap.ker_eq_bot'.mpr;intro y z
   apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero reg;intro j
   have val:=congrFun (show M y=0 from z) j
   change D j y=0 at val
   simp only [D,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at val
   have eq:(∑i,(((j.val+1:ℕ):ℝ)*x i^j.val)*(proj i) y)=((j.val+1:ℕ):ℝ)*(∑i,y i*x i^j.val):=by
     rw [Finset.mul_sum];apply sum_congr rfl;intro i _;dsimp [proj];ring
   rw [eq] at val;exact (mul_eq_zero.mp val).resolve_left (by positivity)
 let E:=LinearEquiv.ofBijective M.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
 exact ⟨E.toContinuousLinearEquiv,df⟩

theorem density (d:ℕ):(gaussianColumn d).map sums≪(volume:Measure (V d)):=by
  let P:=gaussianColumn d
  let U:={x:V d|Function.Injective x}
  have reg:=regular (d:=d)
  have fm:Measurable (@sums d):=by unfold sums;fun_prop
  apply Measure.AbsolutelyContinuous.mk;intro A ma zeroA
  rw [Measure.map_apply fm ma]
  let W:=sums ⁻¹' A ∩ U
  have veq : W=ᵐ[P] sums ⁻¹' A := by
    filter_upwards [reg] with x hx
    exact propext ⟨fun hy=>hy.1,fun hy=>⟨hy,hx⟩⟩
  rw [←measure_congr veq]
  by_contra vP
  obtain ⟨x,hx,support⟩:=exists_mem_forall_mem_nhdsWithin_pos_measure (μ:=P) vP
  obtain ⟨e,der⟩:=deriv x hx.2
  let F:=der.toPartialHomeomorph sums
  have xo: x∈F.source:=der.mem_toPartialHomeomorph_source
  have pos: 0<P (F.source∩W) := support _ (inter_mem (mem_nhdsWithin_of_mem_nhds (F.open_source.mem_nhds xo)) self_mem_nhdsWithin)
  let Y:=A∩F.target∩(F.symm ⁻¹' U)
  have y0:(volume:Measure (V d)) Y=0:=measure_mono_null (fun _ hz=>hz.1.1) zeroA
  have invd : DifferentiableOn ℝ F.symm Y := by
    intro y hy
    obtain ⟨E,dy⟩:=deriv (F.symm y) hy.2
    have eD : HasFDerivAt F (E:(V d)→L[ℝ](V d)) (F.symm y) :=dy.hasFDerivAt
    exact (F.hasFDerivAt_symm hy.1.2 eD).differentiableAt.differentiableWithinAt
  have iz:=MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume:Measure (V d)) invd y0
  have acP : P ≪ (volume:Measure (V d)):=ac d
  apply pos.ne'
  apply acP
  apply measure_mono_null _ iz
  intro t ht
  refine ⟨F t,⟨⟨ht.2.1,F.map_source ht.1⟩,?_⟩,F.left_inv ht.1⟩
  change F.symm (F t)∈U;rw [F.left_inv ht.1];exact ht.2.2

end SelfNormalized.PowerSumDensity
#print axioms SelfNormalized.PowerSumDensity.density
