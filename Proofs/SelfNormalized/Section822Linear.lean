import SelfNormalized.Section822Window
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
variable {F:Table p} {G T d:ℝ}
variable {v:ℝ}

def Usable (M κ U L b ρ u W:ℝ) :=
  ∃ c z δ:ℝ, 0<c ∧ c≤1/2 ∧ 0≤z ∧ 0<δ ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p], rate n p≤δ →
    ∀s:ℝ, 4≤u*s → |s|≤W*√(logSize n p) →
      Fits n p ⌈5*(1+log n)⌉₊ s (height n p c) c L M κ U b ρ 5 z

theorem recover (data:dataClass P M κ U)
    (fac:∀i j,(∑l,A' i l*A' j l)=WildCountSupport.Specification.correl P i j)
    (kp0:0<κ) (up:0<U) (gn:0≤G) (mn:0≤M)
    (cr:projectedGap P m b ρ) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (size:a^2*gramMass F^2≤G*logSize 1 p)
    (cp:0<c) (dp:0<d) (ds:d/rootDim p≤s)
    (zn:0≤z) (ep:0<η) (tc:curve A' s∈Icc η (1-η))
    (bud:Fits n p m s (height n p c) c (M*G) M κ U b ρ 5 z)
    (e₁:(sample P n).real (Moving.lost n p (s-d/rootDim p) c)≤D*rate n p^2)
    (e₂:(sample (law (negs p) P) n).real (Moving.lost n p (s-d/rootDim p) c)≤D*rate n p^2) :
    |(sample P n).real {x | ∀j,Moving.linearTest P F a s x j≤s} - curve A' s| ≤
      (M*G/c^2+M*G/(d/2)^2+D+D+sieveCost 5 U η z)*rate n p^2 := by
  have sc:=Moving.marks_score (n:=n) data mn gn size
  have sn:0≤s:=radius_nonneg A' ep tc
  have q:=sieve data sc fac kp0 up (mul_nonneg mn gn) mn cr bp rn rho sn le_rfl zn ep tc bud
  have pr:=Moving.hit_price (n:=n) data mn gn size (half_pos dp)
  have g:=restore P n F a d c s (ceiling n p c) dp ds
  dsimp only at g
  rw [abs_sub_comm] at g
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (g.trans ?_) q)
  exact (add_le_add (add_le_add (add_le_add (lost_rate sc cp) pr) e₁) e₂).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.Signed
