import SelfNormalized.Section822SieveAt
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}

def Fits (n p m:ℕ) (s H r L M κ U b ρ C z:ℝ) : Prop :=
  ∀ J:Finset (Fin p), 1≤J.card → J.card≤truncOrder (rate n p) →
    ∃ g:Budget n p J.card m s H r L M κ U b ρ, g.value≤C*z^J.card

def sieveCost (C U η z:ℝ):= C*(sumBudget U η z+exp 1)+(1+sumBudget U η (exp 1))

theorem sieve
    (data:dataClass P M κ U) (sc:Score P h L)
    (fac:∀i j,(∑l,A' i l*A' j l)=WildCountSupport.Specification.correl P i j)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M)
    (cr:projectedGap P m b ρ) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (sn:0≤s) (cn:5≤C) (zn:0≤z) (ep:0<η)
    (tc:curve A' s∈Icc η (1-η)) (bud:Fits n p m s H r L M κ U b ρ C z) :
    |maskCDF (sample P n) univ (modulus (mark h H (ceiling n p r) s)) s - curve A' s| ≤
        sieveCost C U η z * (rate n p)^2 := by
  have q:=Moving.sum_charge_local (n:=n) (X:=modulus (mark h H (ceiling n p r) s))
    data fac up ep tc zn (show 0≤C by linarith) (by
      intro J ne ku
      obtain ⟨g,hh⟩:=bud J ne ku
      exact local_error data sc fac kp0 up ln mn cr bp rn rho J ne g sn cn hh)
  have d:=Moving.sum_sieve (n:=n) data fac up ep tc
    (modulus (mark h H (ceiling n p r) s)) (fun j=>(mark_meas n sc.meas H _ s j).abs)
  rw [←rate_squared] at q
  unfold sieveCost
  rw [add_mul]
  exact d.trans (add_le_add q le_rfl)

end OrdinaryWildThreeHalves.EvenFit.Signed
