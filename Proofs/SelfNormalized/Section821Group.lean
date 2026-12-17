import SelfNormalized.Section821Pair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

theorem independent_half {l:ℕ} [NeZero (k+l)] [NeZero p] {d:ℝ}
    (data:dataClass P M κ U) (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (Mn:0≤M) (ep:0<η) (eu:η<1/2) (central:curve F s∈Icc η (1-η))
    (f:Rows k p→ℝ) (hf:∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d):
    Costs (k+l) P s f d:=by
  let A:=F
  let e:=η/2
  have ep':0<e:=by dsimp [e];positivity
  have eu':e<1:=by dsimp [e];linarith
  let n:=k+l
  let m:=sqrt (n:ℝ)
  let D:=logSize n p
  let H:=1*m/sqrt D
  let S:=gaussianSaddleCap e
  have sn:0≤S:=sqrt_nonneg _
  have a:=Move.central_abs A ep central
  have std:fourthClass P (expanded M η):=by
    intro j;refine ⟨(data.1 j).2.2.1,(data.1 j).2.2.2.trans ?_⟩
    exact le_mul_of_one_le_left Mn (one_le_exp_iff.mpr (show 0≤2*S by positivity))
  refine ⟨hf P std,?_⟩
  intro j
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have mp:0<m:=sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
  let G:=fun x:Vec p=>s/m*cut H (x j)
  have gm:Measurable G:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x):|G x|≤S:=by
    have h₁:|s|≤S*sqrt D:=gaussian_central_absolute P A data fac ep' eu' a
    dsimp only [G];rw [abs_mul,abs_div,abs_of_pos mp]
    apply (mul_le_mul (div_le_div_of_nonneg_right h₁ mp.le)
      (abs_cut_cap (by unfold H;positivity) _) (abs_nonneg _) (by positivity)).trans_eq
    dsimp only [H];field_simp
  have eq:tiltedRows P k (s/m) H j=sample (rowTilt P G gm cap) k:=sample_tilt_eq P G gm cap _
  change Charge (tiltedRows P k (s/m) H j) f d
  rw [eq];exact hf _ (fun i=>tilted_fourth P data i G gm cap)

theorem group {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},curve A s∈Icc η (1-η)→0≤d→
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∀(f:Rows k p→ℝ), (∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d)→
    (∀x,f (rows (negs p) x)=f x)→
    (sample P (k+l)).real {x|edge P D₀ a₀ s x≤f (halves k l x).1}≤
      C*(d+(rate (k+l) p)^2):=by
  obtain ⟨C,cp,q⟩:=pair up r0 r1 Mn Kp ep eu gn
  refine ⟨C,cp,?_⟩
  intro k l p _ _ _ _ bk bl P κ A data gap fac s d cent dn D₀ a₀ mass f hf inv
  have cf:Pair (k+l) P s f d:=by
    refine ⟨independent_half data fac Mn ep eu cent f hf,?_⟩
    simp_rw [inv]
    exact independent_half (rotated (negs p) P data) (F:=A)
      (fun i j=>(fac i j).trans (neg_corr P i j).symm) Mn ep eu cent f hf
  have z(Q:ProbabilityMeasure (Vec p)):Costs (k+l) Q s (fun _:Rows l p=>0) d:=by
    have h(μ:Measure (Rows l p)):Charge μ (fun _=>0) d:=
      ⟨measurable_const,fun _=>le_rfl,integrable_zero _ _ _,by simpa using dn⟩
    exact ⟨h _,fun _=>h _⟩
  simpa only [add_zero] using q bk bl P A data gap fac cent dn D₀ (a:=a₀) mass f (fun _=>0) cf ⟨z _,z _⟩

end OrdinaryWildThreeHalves.EvenFit.Moving
