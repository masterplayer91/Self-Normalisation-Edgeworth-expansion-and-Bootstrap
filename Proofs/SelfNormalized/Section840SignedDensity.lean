import SelfNormalized.Section839Transform
/-! Signed one-sided density for a displaced tangent score. The multiplier
    of the common score enters through its covariance with the linear
    coordinate, represented in the second Hermite slot. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Section811
def thirdSlot (n:ℕ) (J:Fin k→Fin p) (i j l:Fin k) (x:Vec p):ℝ:=
  x (J i)*x (J j)*x (J l)/(6*(√n)^3)
def secondSlot (n:ℕ) (J:Fin k→Fin p) (s:ℝ) (h:Vec p→ℝ) (i j:Fin k) (x:Vec p):ℝ:=
  x (J i)/√n * ((s/2+√(logSize n p)*h x)/n) -
    x (J i)*x (J j)*x (J j)/(√n)^3*(s/2)

def cumulant3 (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (i j l:Fin k) :=
  ∫x,thirdSlot n J i j l x ∂(P:Measure (Vec p))

def cumulant2 (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (s:ℝ)
    (h:Vec p→ℝ) (i j:Fin k):=∫x,secondSlot n J s h i j x ∂(P:Measure (Vec p))

def scoreDensity (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (D:Fin k→Vec p) (s:ℝ) (h:Vec p→ℝ) (w:Vec p) :=
  1+(n:ℝ)*((∑i,∑j,∑l,cumulant3 n P J i j l*One.fitCubic (D i) (D j) (D l) w)+
    ∑i,∑j,cumulant2 n P J s h i j*fitQuadratic (D i) (D j) w)

end OrdinaryWildThreeHalves.EvenFit.Signed
