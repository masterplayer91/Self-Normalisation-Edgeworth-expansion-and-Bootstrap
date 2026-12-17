import GaussianCountAll
import CommonSigned
import LocalizedRectangles
import ExitSectors

noncomputable section
namespace SelfNormalized.PhysicalAssembly
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve
open scoped BigOperators Topology

abbrev mat (p:ℕ) := Matrix (Fin p) (Fin p) ℝ

def targetRate (a b q D : ℝ) := a+b*D^(q+1)

/-- Static geometric facts for the outputs of the independently proved Gaussian localization. -/
theorem normalize_box {p} (A : mat p) {E : Set (Vec p)} {H v : ℝ} (rect : isRectangle E)
    (bound:E⊆cube H) (pos:0<v) (mass:v≤gaussianBoundary A E 0) :
    ∃ I : Fin p→Set ℝ, E=box I ∧ (∀j,(I j).OrdConnected) ∧ ∀j,I j⊆Set.Icc (-H) H := by
  obtain ⟨I,ord,rfl⟩:=rect
  let J:=fun j=>I j∩Set.Icc (-H) H
  refine ⟨J,?_,fun j=>by letI:=ord j;unfold J;infer_instance,fun _=>Set.inter_subset_right⟩
  ext x;constructor
  · intro hx j;exact ⟨hx j,abs_le.mp (bound hx j)⟩
  · intro hx j;exact (hx j).1

theorem measurable_hit {p} {I : Fin p→Set ℝ} (ord:∀j,(I j).OrdConnected) (J : Finset (Fin p)) :
    MeasurableSet {x | J⊆violations I x} := by
  have e : {x | J⊆violations I x} = ⋂j:J,(fun x : Vec p=>x j) ⁻¹' (I j)ᶜ := by
    ext x;simp [violations,exitPattern,Finset.subset_iff]
  rw [e];exact MeasurableSet.iInter fun j=>(ord j).measurableSet.compl.preimage (measurable_pi_apply _)

/-- Class-wide signed cylinder bound; furnished by transferring the all-level projected Gaussian envelope
through the true signed cylinder identity. No small-projection sampling estimate is used here. -/
def RareAt (s:ℕ) (q M κ K C : ℝ) (D:ℝ): Prop :=
  ∀{n p m:ℕ},0<n→0<p→1≤m→tailScale n p q≤exp (1-D)→(wScale n p)^s≤exp (1-D)→
  ∀(P:RowLaw p) (A:mat p),standardRows P→momentBound P q M→spectralBounds P κ K→
  (∀i j,(∑l,A i l*A j l)=correl P i j)→
  ∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Set.Icc (-(truncationHeight p D)) (truncationHeight p D))→
  ∀J:Finset (Fin p),
    |testedQm P (D*paperX n p)⁻¹ n m A {x | J⊆violations I x}| ≤
      exp (C*m*log (exp 1*m*D)+C*m*log (1+(J.card:ℝ)))*
      (standardArray p).real {g|J⊆violations I (correlatedObservation A g)}

/-- Sampling estimates only: remote observations, the physical deletion comparison on a retained rectangle,
and the simultaneous probability comparison to the literal iid-moment signed polynomial on its intersections.
The value c is chosen before the requested precision; the resulting degree scale L is chosen before C. -/
def SamplingAt (s:ℕ) (q M κ K bC ρ c precision L C Cstar Cdel Cout D:ℝ):Prop :=
  ∀{n p:ℕ},0<n→0<p→
  let b:=tailScale n p q
  let a:=(wScale n p)^s
  b+a=exp (1-D)→
  ∀(P:RowLaw p) (A:mat p),standardRows P→momentBound P q M→spectralBounds P κ K→
  (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→
  (∀T,isRectangle T→ rectangleMass P n (T\(T∩cube (truncationHeight p D))) ≤ Cout*targetRate a b q D) ∧
  ∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Set.Icc (-(truncationHeight p D)) (truncationHeight p D))→
  (exp (1-D))^4≤gaussianBoundary A (box I) 0→
  ∃ cap : ℝ → ℝ, Measurable cap ∧ (
   let τ :=(D*paperX n p)⁻¹
   |rectangleMass P n (box I)-(rowArray n P).real {x|modifiedStatistic τ cap x∈box I}|≤Cdel*(b*D^(q+1)+(b+a)^2) ∧
   (∀ i : ℕ, 1 ≤ i → i ≤ min (sieveCutoff D (L+1) C K 2) p → ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
   |(rowArray n P).real {x|J⊆violations I (modifiedStatistic τ cap x)}-
      testedQm P τ n (physicalCap L D) A {x|J⊆violations I x}| ≤
      exp (-precision*D)*(c^i*(standardArray p).real {g | J⊆violations I (correlatedObservation A g)})))

def SamplingInputs (s:ℕ) (q M κ K bC ρ :ℝ):Prop :=
  ∃c:ℝ,0≤c ∧ ∀ precision:ℝ,∃ L:ℝ,0<L ∧ ∀ C:ℝ,0<C→∃ Cstar Cdel Cout:ℝ,
  0<Cstar ∧ 0≤Cdel ∧ ∀ᶠ D:ℝ in atTop, SamplingAt s q M κ K bC ρ c precision L C Cstar Cdel Cout D

theorem physical_degree {L C : ℝ} (lpos:0<L) (cpos:0<C):
    ∀ᶠ D:ℝ in atTop,
    1≤physicalCap L D ∧ (physicalCap L D:ℝ)≤D ∧
    (physicalCap L D:ℝ)*log D≤(L+1)*D ∧ C*(physicalCap L D:ℝ)≤D/2 := by
  filter_upwards [capEventually lpos (le_max_left 1 C) 1,eventually_gt_atTop (1:ℝ)] with D c d
  have dp:0<D:=by linarith
  have lg:0<log D:=log_pos d
  have cp:0≤L*D/log D:=by positivity
  have b: (physicalCap L D:ℝ)≤L*D/log D+1 := (Nat.ceil_lt_add_one cp).le
  have eq:(L*D/log D)*log D=L*D:=div_mul_cancel₀ _ lg.ne'
  have b':=mul_le_mul_of_nonneg_right b lg.le
  rw [add_mul,eq,one_mul] at b'
  have ll:=log_le_sub_one_of_pos dp
  refine ⟨c.1,c.2.2,by nlinarith,?_⟩
  have cc:= (div_le_iff₀ dp).mp c.2.1
  linarith [mul_le_mul_of_nonneg_right (le_max_right 1 C) (Nat.cast_nonneg (physicalCap L D):0≤(physicalCap L D:ℝ))]

theorem scale_small {r γ D₀:ℝ} (rp:0<r) (ga:γ=exp (1-D₀)) (de:2≤D₀) (rr:r≤γ) :
    D₀≤logCut r ∧ r=exp (1-logCut r) := by
  have r1:r≤1:=rr.trans (ga▸exp_le_one_iff.mpr (by linarith))
  have lr:=log_nonpos rp.le r1
  have le:=log_le_log rp rr
  rw [ga,log_exp] at le
  simp only [logCut,log_inv,max_eq_right (neg_nonneg.mpr lr)]
  constructor <;> first|linarith|convert (exp_log rp).symm using 1;ring

/-- Prove the literal full-dimensional rate from the named sampling comparisons and the physical rare envelope.
The common signed measure, polynomial comparison, Gaussian Hölder and endpoint reductions are all derived. -/
theorem rate_of_sampling_and_rare {s:ℕ} (ss:2≤s) {δ M κ K bC ρ:ℝ}
    (d0:0≤δ) (d1:δ≤1) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (rare:∃C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,RareAt s (s+1+δ) M κ K C D)
    (samples:SamplingInputs s (s+1+δ) M κ K bC ρ) : HighOrderRemainder s δ M κ K bC ρ := by
  let q:ℝ:=s+1+δ
  have lo:(s+1:ℕ)≤q := by dsimp [q];push_cast;linarith
  have hi:q≤(s+2:ℕ) := by dsimp [q];push_cast;linarith
  have q0:0≤q:=(Nat.cast_nonneg _).trans lo
  obtain ⟨c,cp,request⟩:=samples
  let precision:=momentExponent K c+2
  obtain ⟨L,lp,forC⟩:=request precision
  obtain ⟨C,cpos,rareBd⟩:=rare
  obtain ⟨Cstar,Cdel,Cout,Csp,Cdp,sampling⟩:=forC C cpos
  obtain ⟨Ccoef,Cep,polynomial⟩:=populationPolynomialApproximation s ss lo hi m0 lp kp Kp
  have all:=((rareBd.and sampling).and polynomial).and (physical_degree lp cpos)
  obtain ⟨A₀,ready⟩:=eventually_atTop.1 all
  let D₀:=max (max 2 (exp 1)) A₀
  have d₂:2≤D₀:=(le_max_left _ _).trans (le_max_left _ _)
  have de:exp 1≤D₀:=(le_max_right _ _).trans (le_max_left _ _)
  let γ:=exp (1-D₀)
  let H:=uniformOrderConstant s (gaussianOrderConstant κ) M
  have hpH:0≤H:=by
    have hgg:0≤gaussianOrderConstant κ:=by unfold gaussianOrderConstant;positivity
    unfold H uniformOrderConstant;apply sum_nonneg;intro i _;apply sum_nonneg;intro d _;positivity
  let Z:=rareConstant s κ M
  have Zp:0≤Z:=rareConstant_nonneg _ _ m0
  apply high_order_of_uniform_analytic_inputs d0 Kp
  refine {γ:=γ,thresholdPositive:=exp_pos _,thresholdSmall:=exp_le_exp.mpr (by linarith),
          c:=c,cNonneg:=cp,Cstar:=Cstar,CstarPositive:=Csp,
          Cdel:=Cdel,deletionNonneg:=Cdp,Ccoef:=Ccoef,coefNonneg:=Cep.le,Cout:=Cout,Ctrim:=4*Z,Csmall:=2*Z,
          smallNonneg:=by positivity,H:=H,Hnonneg:=hpH,estimates:=?_}
  intro n p hn hp P A std mom sp fac gap
  let b:=tailScale n p q
  let a:=(wScale n p)^s
  let D:=logCut (b+a)
  have ellp:0<ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  have bp:0<b:=by dsimp [b,tailScale];positivity
  have wp:0≤wScale n p:=by dsimp [wScale];positivity
  have ap:0≤a:=pow_nonneg wp s
  have rp:0<b+a:=by linarith
  constructor
  · intro small
    obtain ⟨above,eps⟩:=scale_small rp (γ:=γ) rfl d₂ small
    change D₀≤D at above
    change b+a=exp (1-D) at eps
    obtain ⟨⟨⟨rareHere,sampleHere⟩,polyHere⟩,deg⟩:=ready D ((le_max_right _ _).trans above)
    obtain ⟨dp1,dup,db,dc⟩:=deg
    have d2:2≤D:=d₂.trans above
    have bsm:b≤exp (1-D):=eps ▸ le_add_of_nonneg_right ap
    have asm:a≤exp (1-D):=eps ▸ le_add_of_nonneg_left bp.le
    have e1:exp (1-D)≤1:=exp_le_one_iff.mpr (by linarith)
    have reg:wScale n p≤1:=by
      by_contra! big
      have bpow:1<(wScale n p)^s:=one_lt_pow₀ big (by omega)
      linarith [asm.trans e1]
    obtain ⟨crop,sample⟩:=sampleHere hn hp eps P A std mom sp fac gap
    intro T rt
    obtain ⟨trim,⟨E,re,te,inC,gE,smallE⟩⟩:=localized_expansion_rectangles hn hp P A lo m0 kp Kp d2 std mom sp fac rt reg
    obtain ⟨I,eI,ord,ib⟩:=normalize_box A re inC (by positivity : 0<(exp (1-D))^4) gE
    subst E
    let S:=T∩cube (truncationHeight p D)
    have dge:1≤D:=by linarith
    have rBd:b+a≤targetRate a b q D:= by
      dsimp [targetRate];linarith [mul_le_mul_of_nonneg_left (one_le_rpow dge (by linarith : 0≤q+1)) bp.le]
    have er:exp (1-D)≤targetRate a b q D:=by rw [←eps];exact rBd
    have trimscale:=mul_le_mul_of_nonneg_left er (show 0≤4*Z by positivity)
    have smallscale:=mul_le_mul_of_nonneg_left er (show 0≤2*Z by positivity)
    refine ⟨S,I,Set.inter_subset_left,te,crop T rt,trim.trans trimscale,
      smallE.imp id (fun h=>h.trans smallscale),?_⟩
    let τ:=(D*paperX n p)⁻¹
    let m:=physicalCap L D
    obtain ⟨cap,mc,del,proj⟩:=sample I ord ib gE
    obtain ⟨U,V,mU,mV,normalize,mass,faces⟩:=commonSignedQm P A kp Kp std sp fac τ n m
    have rect : isRectangle (box I):=⟨I,ord,rfl⟩
    have coef:=polyHere hn hp bsm asm P A (box I) std mom sp fac rect
    have sqrt1:√(gaussianBoundary A (box I) 0)≤1:=by simpa using sqrt_le_sqrt (show gaussianBoundary A (box I) 0≤1 from measureReal_le_one)
    have retained:exp (-(4*D))≤gaussianBoundary A (box I) 0:=by
      apply le_trans _ gE;rw [←exp_nat_mul];apply exp_le_exp.mpr;norm_num;linarith
    have holder : CountHolder (gaussianWeight A I) (fun j=>intersection (gaussianWeight A I) {j}) K := by
      cases p with
      | zero=>omega
      | succ k=>exact GaussianCountClosure.countHolder_intervals P A Kp std sp fac I ord (fun j=>(ord j).measurableSet)
    refine ⟨⟨U,V,mU,mV,fun j=>(ord j).measurableSet,τ,cap,mc,m,C,L+1,cpos.le,
      by exact_mod_cast (show 0<m from dp1),dup,db,dc,⟨normalize,retained,holder,del,?_,?_,?_⟩⟩⟩
    · intro i i1 i2 J hJ
      rw [mass _ (measurable_hit ord _)]
      simpa only [neg_mul] using proj i i1 i2 J hJ
    · intro i _ J hJ
      have eq : J.card=i := (mem_powersetCard.mp hJ).2
      rw [mass _ (measurable_hit ord _),←eq]
      exact rareHere hn hp dp1 bsm asm P A std mom sp fac I ord ib J
    · rw [mass _ (rect_measurable rect)]
      have bn:0≤b*D^q+a:=by positivity
      apply coef.trans
      exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left sqrt1 Cep.le) bn
  · intro _ T rt j hj
    apply coarsePopulationCoef hn hp P A T lo m0 kp Kp std mom sp fac rt
    have hj':j<s-1:=mem_range.mp hj
    omega

end SelfNormalized.PhysicalAssembly
