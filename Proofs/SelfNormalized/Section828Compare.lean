import SelfNormalized.Section828Model
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


theorem rank_replace {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {m f g i:X→ℝ} {R E:ℝ}
    (mi:Measurable m) (mb:∀x,|m x|≤B) (bn:0≤B)
    (ii:Integrable i Q) (fi:Integrable f Q) (gi:Integrable g Q)
    (face:(∫x,|i x-f x| ∂Q)≤L)
    (plain:(∫x,|g x-a| ∂Q)≤R)
    (fourier:|∫x,m x*(f x-g x) ∂Q|≤E):
    |∫x,m x*(i x-a) ∂Q|≤E+B*(L+R):=by
  have int (v:X→ℝ) (iv:Integrable v Q):Integrable (fun x=>m x*v x) Q:=by
    refine (iv.abs.const_mul B).mono' (mi.aestronglyMeasurable.mul iv.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (mb x) (abs_nonneg _)
  have ij:Integrable (fun x=>i x-f x) Q:=ii.sub fi
  have ia:Integrable (fun x=>g x-a) Q:=gi.sub (integrable_const _)
  have e:(fun x=>m x*(i x-a))=
      fun x=>m x*(f x-g x)+(m x*(i x-f x)+m x*(g x-a)):=by funext x;ring
  have est (v:X→ℝ) (iv:Integrable v Q) {W:ℝ} (val:(∫x,|v x| ∂Q)≤W):
      |∫x,m x*v x ∂Q|≤B*W:=by
    refine abs_integral_le_integral_abs.trans ((integral_mono (int _ iv).abs
      (iv.abs.const_mul B) ?_).trans ?_)
    · intro x;change |m x * v x|≤B*|v x|;rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mb x) (abs_nonneg _)
    rw [integral_const_mul];exact mul_le_mul_of_nonneg_left val bn
  have rr:Integrable (fun x=>m x*(i x-f x)+m x*(g x-a)) Q:=(int _ ij).add (int _ ia)
  have mm:Integrable (fun x=>m x*(f x-g x)) Q:=int _ (fi.sub gi)
  rw [e,integral_add mm rr,integral_add (int _ ij) (int _ ia),mul_add B]
  exact (abs_add_le ..).trans (add_le_add fourier
    ((abs_add_le ..).trans (add_le_add (est _ ij face) (est _ ia plain))))

variable [NeZero p] [NeZero n] {S:Set (Rows n p)} {G:Rows n p→ℝ}

theorem gauss_replace {R:ℝ} (ap:a∈Icc (0:ℝ) 1) (rn:0≤R)
    (gi:Integrable G (sample P n)) (clip:∀x,G x∈Icc (0:ℝ) 1)
    (bad:(sample P n).real S≤L/(n:ℝ)^2)
    (good:∀x∉S, |G x-a|≤R/(n:ℝ)^2):
    (∫x, |G x-a| ∂sample P n)≤(R+L)/(n:ℝ)^2:=by
  have h:Integrable (fun x=>|G x-a|) (sample P n):=(gi.sub (integrable_const _)).abs
  have e:=exceptional_integral h (integrable_const (1:ℝ)) (fun _=>zero_le_one)
    (div_nonneg rn (sq_nonneg (n:ℝ))) zero_le_one
    (fun x=>abs_le.mpr ⟨by linarith [(clip x).1,ap.2],by linarith [(clip x).2,ap.1]⟩)
    (fun x hx=>by simpa using good x hx) bad (le_refl _)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,one_mul,mul_one,add_div] using e

end SelfNormalized.TwoRunBounds.Pop
end
