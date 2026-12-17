import RetainedProjectionPart
import PopulationJoint
import ProjectionCutoff
import ExplicitPopulation
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset Filter Set
open RetainedJoin PopulationAssembly CutProjection CoarseSample ProjectionSummation PhysicalAssembly
open scoped BigOperators Topology

/-- The projection half of the retained sampling hypothesis with its full
quantifier order. Z is fixed before precision, L is fixed before the sieve
slope, and the Cramér projection constant is uniform in n,p and the row law. -/
theorem retainedProjectionComplete {κ K bC ρ:ℝ}(kp:0<κ)(Kp:0<K)(bp:0<bC)(r0:0≤ρ)(r1:ρ<1) :
    ∃Z:ℝ,1≤Z ∧ ∀{q M:ℝ}(s:ℕ),3≤q→0≤M→2≤s→∀precision:ℝ,0<precision→
    ∃L:ℝ,0<L ∧ ∀C:ℝ,0<C→∃Cstar:ℝ,0<Cstar ∧ ∀ᶠ D:ℝ in atTop,∀{n p:ℕ}(P:RowLaw p)(A:mat p),
      0<n→0<p→tailScale n p q≤exp (1-D)→
      ((wScale n p)^s≤exp (1-D) ∨ (q≤4 ∧ ∀i j l,third P i j l=0))→
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→projectedPart (n:=n) P A M K Z precision L C D:=by
  obtain ⟨Z,Z1,proj⟩:=sampling_joint_exits kp Kp bp r0 r1
  refine ⟨Z,Z1,?_⟩
  intro q M s q3 m0 ss precision pp
  obtain ⟨L,lp,params⟩:=proj s q3 m0 ss precision pp
  refine ⟨L,lp,?_⟩
  intro C Cp
  obtain ⟨Aclass,Cstar,A1,csp,geom⟩:=retained_geometry_constants (q:=q) (M:=M) (L:=L) (C:=C) (K:=K) (by linarith) m0
  refine ⟨Cstar,csp,?_⟩
  filter_upwards [params Aclass (lt_of_lt_of_le zero_lt_one A1),geom] with D all shapes
  intro n p P A hn hp sm regime std mom spec fac gap I ord width i ip size J member
  have bounds:=shapes hn hp sm
  have rank:i≤sieveCutoff D (L+1) C K 2:=size.trans (min_le_left ..)
  exact all P A J I hn hp ip (Finset.mem_powersetCard.mp member).2 (rank.trans bounds.2.1)
    ((Nat.cast_le.mpr rank).trans bounds.1) sm regime std mom spec fac gap ord width

/-- The single remaining retained comparison for the deterministic cap used
by the Fourier projection, stated separately so it can be filled by clipped
row deletion and the curvature-plateau estimate. -/
def deletionForCap (z:Bool)(s:ℕ)(q M κ K bC ρ:ℝ):Prop:=
  ∃Cdel:ℝ,0≤Cdel ∧ ∀ᶠ D:ℝ in atTop, ∀{n p:ℕ}(P:RowLaw p)(A:mat p),0<n→0<p→
  tailScale n p q+scaleA z s n p=exp (1-D)→standardRows P→momentBound P q M→spectralBounds P κ K→
  (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 bC ρ→lawMode z P→
  ∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Icc (-sampleHeight M p D) (sampleHeight M p D))→
  (exp (1-D))^4≤gaussianBoundary A (box I) 0→
  |rectangleMass P n (box I)-(rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ (retainedCap p D) x∈box I}|≤
    Cdel*(tailScale n p q*D^(q+1)+(tailScale n p q+scaleA z s n p)^2)

theorem samplingOfDeletion {z:Bool}{s:ℕ}{q M κ K bC ρ:ℝ}(ss:2≤s)(q3:3≤q)(zq:z=true→q≤4)
    (hM:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<bC)(r0:0≤ρ)(r1:ρ<1)(deletion:deletionForCap z s q M κ K bC ρ):
    Sampling z s q M κ K bC ρ:=by
  obtain ⟨Z,z1,pcs⟩:=retainedProjectionComplete kp Kp bp r0 r1
  obtain ⟨Cdel,cdp,del⟩:=deletion
  refine ⟨Z,zero_le_one.trans z1,?_⟩
  intro precision pp
  obtain ⟨L,lp,pc⟩:=pcs s q3 hM ss precision pp
  refine ⟨L,lp,?_⟩
  intro C cp
  obtain ⟨Cstar,csp,run⟩:=pc C cp
  refine ⟨Cstar,Cdel,csp,cdp,?_⟩
  filter_upwards [run,del] with D ph dh
  intro n p hn hp b a sm P A std mom spec fac gap mode
  have el:0<ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have bp0:0≤b:=by dsimp [b,tailScale];positivity
  have a0:0≤a:=by cases z <;> simp [a,scaleA];unfold wScale;positivity
  have tb:b≤exp (1-D):=sm ▸ le_add_of_nonneg_right a0
  have wa:a≤exp (1-D):=sm ▸ le_add_of_nonneg_left bp0
  have reg:(wScale n p)^s≤exp (1-D) ∨ (q≤4 ∧ ∀i j l,third P i j l=0):=by
    cases z with | false=>exact Or.inl wa | true=>exact Or.inr ⟨zq rfl,mode rfl⟩
  have pp0:0<(1+log (n:ℝ)):=by linarith [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast hn)]
  have card:1≤⌈Cstar*(1+log n)⌉₊:=Nat.ceil_pos.mpr (mul_pos csp pp0)
  have one:projectedGap P 1 bC ρ:=fun S ne le u v size=>gap S ne (le.trans card) u v size
  exact samplingWithSameCap P A s q M K Z precision L C Cdel D a b
    (ph P A hn hp tb reg std mom spec fac gap) (dh P A hn hp sm std mom spec fac one mode)

end SelfNormalized.RowCoefficient
