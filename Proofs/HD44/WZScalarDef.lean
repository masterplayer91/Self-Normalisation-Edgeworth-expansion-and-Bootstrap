import HD44.WYRowsDef
import HD44.GradeRemainder
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}


/-- Second-order chart expansion with a real parameter and complex coefficients. -/
def QuadraticExp (X : ℝ → ℂ) (A B : ℂ) :=
  Tendsto (fun h : ℝ => (X h - ((h:ℂ)*A + (h:ℂ)^2*B))/(h:ℂ)^2) (𝓝[≠] (0:ℝ)) (𝓝 0)

def mix4 (a b U : ℂ) := a^3*b/6 + a*b^3/6 + a*b*U
def mix6 (a b U V : ℂ) := a^5*b/120 + a^3*b^3/36 + a*b^5/120 +
  (a^3*b/6 + a*b^3/6)*U + a*b*(V+U^2/2)

def stencil4 (f : ℝ → ℂ) (h : ℝ) :=
  (f (2*h) + f (-(2*h)) - 4*(f h + f (-h)) + 6*f 0)/(24*(h:ℂ)^4)
def stencil3 (f : ℝ → ℂ) (h : ℝ) :=
  (f (2*h) - f (-(2*h)) - 2*(f h - f (-h)))/(12*(h:ℂ)^3)
def stencil33 (f : ℝ → ℝ → ℂ) (h : ℝ) :=
  stencil3 (fun s => stencil3 (f s) h) h
def stencil22 (f : ℝ → ℂ) (h : ℝ) :=
  (f (2*h) - 2*f h + f 0)/(2*(h:ℂ)^2)

namespace Scalar
variable {h F G : ℝ → ℂ}

def err (h F : ℝ → ℂ) (c a b : ℂ) (t : ℝ) :=
  (F t - (c + h t*a + (h t)^2*b))/(h t)^2

def E (h F : ℝ → ℂ) (c a b : ℂ) :=
  Tendsto (err h F c a b) (𝓝[≠] (0:ℝ)) (𝓝 0)

def H (t : ℝ) : ℂ := t
def S (t : ℝ) : ℂ := (t:ℂ)^2

theorem H_zero : Tendsto H (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  simpa [H] using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))

theorem S_zero : Tendsto S (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  simpa [S,H] using H_zero.pow 2

theorem H_ne : ∀ᶠ t in 𝓝[≠] (0:ℝ),H t ≠ 0 :=
  by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr ht

theorem S_ne : ∀ᶠ t in 𝓝[≠] (0:ℝ),S t ≠ 0 :=
  H_ne.mono fun _ ht => pow_ne_zero 2 ht

theorem quadraticS (hx : QuadraticExp X U V) :
    E S (fun t => X (t^2)) 0 U V := by
  have e : Tendsto (fun t : ℝ => t^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero 2 ht
  unfold QuadraticExp at hx
  unfold E err S
  simpa only [Function.comp_def,Complex.ofReal_pow,zero_add] using hx.comp e

theorem quadraticH (hx : QuadraticExp X U V) : E H X 0 U V := by
  unfold E err H
  simpa only [QuadraticExp,zero_add] using hx

end Scalar

end HD44.Six.Counts.SparseRank.Tiles
