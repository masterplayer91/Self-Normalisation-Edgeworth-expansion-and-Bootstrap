import SelfNormalized.Section821FlatPrice
import SelfNormalized.Section821FlatRows
import SelfNormalized.Section821LipLaws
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

open SelfNormalized.WildCube (signedError)
def linearCDF (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) :=
  (sample P n).real {x|∀j,linearTest P (priceTable n P F univ s) (1/cubeDerivative P F s) s x j≤s}

/-- No resampling, random normalization or selection remains inside
the reference probability. Both changes of boundary are paid for at
the cubic scale, uniformly in n and p. -/
theorem linear_error (h:Parameters ν B η β M κ U u γ):
    ∃L:ℝ,0<L ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) →
    |signedError ν n P (curve F s) - (linearCDF n P F s-curve F s)| ≤ L*(logSize n p^3/n):=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  obtain ⟨L,lp,err⟩:=shifted_error h
  obtain ⟨_,b,_,bp,ctrl⟩:=shift_transfer h
  let W:=priceConst κ U η
  let G:=(W/b)^2
  obtain ⟨D,dp,bnd⟩:=denominator_bound h.freq_pos h.gap_lo h.gap_hi h.moment up ep eu
    (show 0≤G from sq_nonneg _)
  refine ⟨L+D,by positivity,?_⟩
  intro n p _ _ P F data fac s tc
  have orig:=Move.design data
  let H:=priceTable n P F univ s
  let Q:=cubeDerivative P F s
  have q:=(ctrl n p P F data fac s tc).1
  have t':curve F s∈Icc (η/2) (1-η/2):=
    ⟨by linarith only [ep,tc.1],by linarith only [ep,tc.2]⟩
  have pm:gramMass H≤W*logSize 1 p:=price_norm orig h.lower up F fac ep eu t' n
  have d:=bnd n p P F orig (single_gap zero_lt_one data) fac tc H (shifted_mass pm bp q)
  rw [flat_formula] at d
  rw [add_mul]
  refine (abs_sub_le _ (shiftedCDF n P H (1/Q) s-curve F s) _).trans
    (add_le_add (err n p P F data fac s tc) ?_)
  rw [sub_sub_sub_cancel_right]
  exact d

end OrdinaryWildThreeHalves.EvenFit.Moving
