import SelfNormalized.Section827SymmetryDesign
import SelfNormalized.Section827CombAdjust
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {J:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

variable [NeZero n] [NeZero p]
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r:ℝ}

/-- The frequency test for a varying level and constant aperture shift. -/
def jetBand (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (x:Rows n p) (v:ℝ×ℝ):RankPlane p→ℂ:=
  scatterWeight 4 n (boxProfile w χ (fun t i=>chartWidth x v.1 t i+v.2))

def jetArea (p:ℕ) (η:ℝ):Set (ℝ×ℝ):=
  (Icc η (1-η)) ×ˢ Icc (-(η/(16*p))) (η/(16*p))

/-- Weighted difference estimates on the joint level-aperture domain. -/
def JetLip (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (η c V:ℝ) (x:Rows n p):Prop:=
  let m:=4*firstOrder p (scatterOrder p+1)
  (∀v∈jetArea p η,spectralWeight volume c m n V (jetBand w χ x v)) ∧
  (∀v∈jetArea p η,∀u∈jetArea p η,
    spectralWeight volume c m n (V*‖v-u‖) (fun z=>jetBand w χ x v z-jetBand w χ x u z))

def jetSlope (p:ℕ) (K c V:ℝ):ℝ:=
  adjustCost K c V (4*firstOrder p (scatterOrder p+1))

theorem jetSlope_pos (p:ℕ) (kn:0≤K) (cp:0<c) {V:ℝ} (vp:0<V):
    0<jetSlope p K c V:=adjustCost_pos kn cp vp _

end SelfNormalized.TwoRunBounds
end
