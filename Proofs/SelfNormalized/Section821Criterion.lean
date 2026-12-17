import SelfNormalized.Section821Protected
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

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

open SelfNormalized.Experiments (wildSingle uniformError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube (reference_level signedError)

/-- This is a sufficient local estimate on the original rows alone.
The centering term is an absolute Gaussian intersection. The rate is
required only on subsets of cardinality through truncOrder. -/
def localLinear (M κ U u γ η r z K S:ℝ):Prop:=
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) →
    ∀J:Finset (Fin p), 1≤J.card → J.card≤truncOrder (rate n p) →
    |lawDifferenceAt n P F (activeTest n P F r s) s J| ≤ K*(rate n p)^2*
      (EvenFit.weight F s z J+(2:ℝ)^J.card*(exp (logSize n p)^J.card)⁻¹)

theorem coverage_of_local {K S:ℝ} (h:Parameters ν B η β M κ U u γ)
    (rp:0<r) (zn:0≤z) (kn:0≤K) (sp:0<S)
    (loc:localLinear M κ U u γ η r z K S):
    ∃C S':ℝ,0<C ∧ 0<S' ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      Data S' M κ U u γ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n):=by
  obtain ⟨L,lp,bnd⟩:=active_error h rp
  have bn:0<sumBudget U η z:=exp_pos _
  refine ⟨L+K*(sumBudget U η z+exp 1),max 1 S,by positivity,sp.trans_le (le_max_right ..),?_⟩
  intro n p _ _ P data
  obtain ⟨F,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  apply (SelfNormalized.WildCube.uniform_iff h.eta_pos h.eta_lt P).mpr
  intro a ha
  let s:=factorRadius F a
  have hit:curve F s=a:=reference_level P F data.std fac h.eta_pos ha
  have tc:curve F s∈Icc η (1-η):=by rw [hit];exact ha
  have u₁:=data.restrict (le_max_left 1 S)
  have q:=bnd n p P F u₁ fac s tc
  have l:=loc n p P F (data.restrict (le_max_right 1 S)) fac s tc
  rw [←hit,add_mul]
  exact q.trans (add_le_add le_rfl (sum_charge_local (Move.design u₁) fac
    (h.lower.trans_le h.ordered) h.eta_pos tc zn kn l))

end OrdinaryWildThreeHalves.EvenFit.Moving
