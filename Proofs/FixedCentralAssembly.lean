import FixedNativeClipping
import FixedCommonRate
import CurveEvents
open MeasureTheory Set Real Filter
open scoped BigOperators Topology symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments EndpointVariance ProjectedSandwich FixedRectangle

def NativeCurvature (p:ℕ) (q M b ρ:ℝ):Prop:=
  ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(j:Fin p)(x:ℝ)(strict:Bool),
    momentBound P q M→standardRows P→projectedGap P 1 b ρ→0≤x→1+x≤(n:ℝ)^(1/64:ℝ)→
    let r:=(sqrt n)⁻¹;let τ:=(r*(1+x))⁻¹
    let u:=fun y:Vec p=>truncate τ (y j)
    let f:=fun y:Vec p=>r*u y-r^2*x/2*(u y^2-1)
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real
      ({z|WildFourier.face strict x (Deletion.root (fun i=>u (z i)))} ∆
       {z|WildFourier.face strict x (∑i,f (z i))}) ≤C*(n:ℝ)^(1-q/2)

theorem central_from_native {p:ℕ} (pp:0<p) {q M κ K b ρ:ℝ}
    (q3:3≤q) (q4:q≤4) (m0:0≤M)(kp:0<κ)(Kp:0<K)(bc:0<b)(ρ0:0≤ρ)(ρ1:ρ<1)
    (curvature:NativeCurvature p q M b ρ):Central p q M κ K b ρ:=by
  classical
  obtain ⟨C,c0,native⟩:=curvature
  obtain ⟨D,d0,common⟩:=native_common_rate (p:=p) m0 kp Kp
  obtain ⟨E,e0,tan⟩:=tangent_orthant pp m0 kp Kp bc ρ0 ρ1
  let U:=nativeRawBudget p M
  have u0:0≤U:=by dsimp [U,nativeRawBudget];positivity
  refine ⟨(p:ℝ)*(U+C)+D+E,by positivity,?_⟩
  filter_upwards [native,common,tan,eventual_fixedHeight m0,eventually_ge_atTop 2]
    with n ns cs ts window n2
  intro P A std mom sp fac gap strict t ht
  let ω:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure ω:=Measure.pi.instIsProbabilityMeasure _
  let β:=(n:ℝ)^(1-q/2)
  let s:=fun j=>{x:Rows n p|WildFourier.face (strict j) (t j) (component x j)}
  let v:=fun j=>{x:Rows n p|WildFourier.face (strict j) (t j) (nativeSample t x j)}
  have each (j:Fin p): ω.real (s j ∆ v j)≤(U+C)*β:=by
    let x:=t j;let r:=(sqrt n)⁻¹;let τ:=(r*(1+x))⁻¹
    let S:Set (Vec p):={y|WildFourier.face (strict j) x (y j)}
    have h0:0≤x:=(ht j).1
    have hb:1+x≤(n:ℝ)^(1/64:ℝ):=(add_le_add_left (ht j).2 _).trans window
    have contains:∀y∈S,x≤y j:=by
      intro y hy;cases e:strict j <;> simp [S,WildFourier.face,e] at hy <;> linarith
    have cut:=raw_native_clipping n2 P j S q3 q4 m0 mom std h0 hb contains
    have cv:=ns P j x (strict j) mom std (fun J ne dim=>gap J ne (dim.trans pp)) h0 hb
    let g:Rows n p→ℝ:=fun z=>∑i, (r*truncate τ (z i j)-r^2*x/2*((truncate τ (z i j))^2-1))
    have en(z:Rows n p):nativeSample t z j=g z:=by
      dsimp only [nativeSample,tangentVector,g,r,τ,x];apply Finset.sum_congr rfl;intro i _;ring
    have cv':ω.real (cutEvent τ S ∆ v j)≤C*β:=by
      change ω.real (cutEvent τ S ∆ {z|WildFourier.face (strict j) x (nativeSample t z j)})≤_
      simp_rw [en]
      exact cv
    have c1:ω.real (s j ∆ cutEvent τ S)≤U*β:=cut
    exact (measureReal_symmDiff_le (μ:=ω) (t:=cutEvent τ S) (v j)).trans ((add_le_add c1 cv').trans_eq (by ring))
  let X: Set (Rows n p):={x|(fun j=>component x j)∈event strict t}
  let Z: Set (Rows n p):={x|nativeSample t x∈event strict t}
  have sub:X ∆ Z ⊆ ⋃j,(s j ∆ v j):=by
    intro z diff
    rcases diff with ⟨ha,hb⟩|⟨hb,ha⟩
    · change ¬∀j,z∈v j at hb
      push_neg at hb
      obtain ⟨j,negj⟩:=hb
      exact mem_iUnion.mpr ⟨j,Or.inl ⟨ha j,negj⟩⟩
    · change ¬∀j,z∈s j at ha
      push_neg at ha
      obtain ⟨j,negj⟩:=ha
      exact mem_iUnion.mpr ⟨j,Or.inr ⟨hb j,negj⟩⟩
  have nch: |ω.real X-ω.real Z|≤p*((U+C)*β):=(abs_mass_le_cross ω X Z).trans ((measureReal_mono sub).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _=>each j).trans_eq (by simp))))
  obtain ⟨j,_,jm⟩:=Finset.exists_max_image Finset.univ t (show (Finset.univ:Finset (Fin p)).Nonempty from ⟨⟨0,pp⟩,Finset.mem_univ _⟩)
  let H:=1+t j;let r:=(sqrt n)⁻¹;let τ:=(r*H)⁻¹
  let W:Set (Rows n p):={x|tangentSample τ r t x∈event strict t}
  have subm(i:Fin p):t i≤t j:=jm i (Finset.mem_univ i)
  have t1:1≤H:=by dsimp [H];linarith [(ht j).1]
  have hmax:H≤(n:ℝ)^(1/64:ℝ):=(add_le_add_left (ht j).2 _).trans window
  have charge:H≤1+∑i,t i:=add_le_add_left (Finset.single_le_sum (fun l _=>(ht l).1) (Finset.mem_univ j)) 1
  have nw:=cs P A j t strict q q3 q4 mom std sp fac (fun i=>⟨(ht i).1,subm i⟩) hmax
  have ze:|ω.real Z-ω.real W|≤D*β:=(abs_mass_le_cross ω Z W).trans nw
  have wp:=ts P A t strict q H q3 q4 mom std sp gap fac (fun i=>⟨(ht i).1,(subm i).trans (by dsimp [H];linarith)⟩) t1 charge hmax
  have s1:=abs_sub_le (ω.real X) (ω.real Z) (ω.real W)
  have s2:=abs_sub_le (ω.real X) (ω.real W) (expansion P A (event strict t) 2 n)
  have wabs:|ω.real W-expansion P A (event strict t) 2 n|≤E*β:=wp
  change |ω.real X-expansion P A (event strict t) 2 n| ≤ _
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [div_eq_mul_inv,←rpow_neg np.le,show -((q-2)/2)=1-q/2 by ring]
  change _≤((p:ℝ)*(U+C)+D+E)*β
  nlinarith only [nch,ze,s1,s2,wabs]
end SelfNormalized.FixedDimension
