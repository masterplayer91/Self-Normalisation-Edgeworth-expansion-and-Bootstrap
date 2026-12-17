import SelfNormalized.Section820MidDef
import SelfNormalized.Section820Proxy
import SelfNormalized.Section820Columns
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

variable {b₀ b:ℝ} {x:Rows n p} {w:Vec n}

theorem proxy_keep [NeZero n] (bn:0≤b) (j:Fin p) (e:bandProxy b₀ b x w∉omittedColumn b j):
    x∉omittedColumn b₀ j ∧ resample x w∉omittedColumn b j:=by
  obtain ⟨f,g⟩:=(proxy_mem bn b₀ x w j).mp ((mem_keep ..).mpr e)
  exact ⟨(mem_keep ..).mp f,(mem_keep ..).mp g⟩

theorem proxy_good [NeZero n] {P:ProbabilityMeasure (Vec p)} (bn:0≤b)
    (g:BothGoodMid P b₀ b Q x (resample x w)):
    GoodMid P b Q (bandProxy b₀ b x w):=by
  refine ⟨?_,?_,?_⟩
  · intro j l a d
    obtain ⟨u,v⟩:=proxy_keep bn j a
    obtain ⟨r,s⟩:=proxy_keep bn l d
    simpa only [proxy_eq b w ((mem_keep ..).mpr u),proxy_eq b w ((mem_keep ..).mpr r)]
      using g.1 j l u v r s
  · intro j a
    obtain ⟨u,v⟩:=proxy_keep bn j a
    simpa only [proxy_eq b w ((mem_keep ..).mpr u)] using g.2.1 j u v
  · intro j a
    obtain ⟨u,v⟩:=proxy_keep bn j a
    simpa only [proxy_eq b w ((mem_keep ..).mpr u)] using g.2.2 j u v

theorem proxy_agrees [NeZero n] (bn:0≤b) (b₀:ℝ) (x:Rows n p) (w:Vec n):
    agrees b (bandProxy b₀ b x w) (resample x w):=by
  intro j e
  exact proxy_eq b w ((proxy_mem bn b₀ x w j).mp e).1

end OrdinaryWildThreeHalves.EvenFit.One
