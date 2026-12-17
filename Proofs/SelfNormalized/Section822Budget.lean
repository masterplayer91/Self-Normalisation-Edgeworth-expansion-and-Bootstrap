import SelfNormalized.Section822Stable
import SelfNormalized.Section822Average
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
structure Budget (n p k m:ℕ) (s H r L M κ U b ρ:ℝ) where
  K:ℝ
  E:ℝ
  c:ℝ
  W:ℝ
  B:ℝ
  a:ℝ
  Y:ℝ
  u:ℝ
  sz:|s|+step n p k L ρ≤Y
  sm:2*step n p k L ρ≤(1+|s|)/2
  md:movement k κ U s (step n p k L ρ)≤1
  q:Limits n p k s Y κ K H (ceiling n p r) B c L M ρ
  en:0≤E
  ku:(k:ℝ)≤K
  ru:rate n p≤1
  bc:n*B≤E*(rate n p)^2
  km:k≤m
  ap:0<a
  au:a≤1
  ak:a≤κ/2
  ac:a≤Motion.contraction b (slack ρ)
  fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n
  bulk:26*k*logSize n p≤a*n
  tiltCap:(jitterV n p k L ρ:ℝ)*contourSize k κ Y ≤ 2
  wn:0≤W
  sh:|s|≤W*√(logSize n p)
  cn:0≤r
  un:0≤u
  sz':4≤u*s
  price:(k+1)*exp (u*(k+1)*r)*u^2*(rate n p)^2*L≤logSize n p

def Budget.value (g:Budget n p k m s H r L M κ U b ρ) :=
  blockConstant k g.K g.E g.c L M g.a κ U g.W ρ

def loss (k:ℕ) (D:ℝ):=(4*k+1)*exp (-(((k:ℝ)+1)*D))

theorem oriented
    (data:dataClass P M κ U) (sc:Score P h L)
    (fac:∀i j,(∑l,A' i l*A' j l)=WildCountSupport.Specification.correl P i j)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M)
    (cr:projectedGap P m b ρ) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (J:Finset (Fin p)) (ne:1≤J.card) (g:Budget n p J.card m s H r L M κ U b ρ) (o:Orient p) :
    |stable n (law o P) (idx J) (reflected o h) H (ceiling n p r) s -
        upperIntersection (TwoSided.factor o A') J s| ≤
      g.value*(logSize n p^3/n)*upperIntersection (TwoSided.factor o A') J s +
        loss J.card (logSize n p) := by
  letI:NeZero J.card:=⟨by omega⟩
  have d:=rotated o P data
  have f:=factor_ok o fac
  rw [population_intersection_precision _ d kp0 up _ f J s]
  exact stable_intersection d (score_rotated o sc) (idx J)
    (fun j i=>TwoSided.factor o A' (idx J j) i)
    (fun j l=>f (idx J j) (idx J l)) g.sz g.sm g.md g.q kp0 up ln mn g.en g.ku
    g.ru g.bc (rotate_gap o cr) g.km bp rn rho g.ap g.au g.ak g.ac g.fit g.bulk
    g.tiltCap g.wn g.sh g.cn g.un g.sz' g.price

end OrdinaryWildThreeHalves.EvenFit.Signed
