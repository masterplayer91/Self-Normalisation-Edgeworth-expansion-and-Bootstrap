import SelfNormalized.Section820BandScale
import SelfNormalized.Section820BandSpectral
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

variable {b₀ b R A M₁:ℝ} {x:Rows n p} {w:Vec n}

theorem protected_average (g:x∉bandE n p M b₀) (j:Fin p) (a:j∈keepColumns b₀ x):
    |(∑i,x i j)/n|≤bandH n p M b₀:=
  le_of_not_ge (fun h=>g ⟨j,Or.inr ⟨a,h⟩⟩)

theorem proxy_means [NeZero n] [NeZero p] (bn:0≤B) (tn:0≤b₀)
    (scale:b₀*(B+1)≤b/4)
    (fit:BandFits n p M M₁ κ B b₀ b R) (g:x∉bandE n p M b₀)
    (e:pairRows x w∉bandE n p M₁ b) (s:w∉multE n p B) (j:Fin p)
    (a:j∈keepColumns b₀ x) (f:ℝ→ℝ) (fi:∀y,|y|≤bandMid n p b→f y=y)
    (fb:∀y,|y-f y|≤|y|):
    |(∑i,f (bandProxy b₀ b x w i j))/n|≤bandH n p M₁ b:=by
  have wb:∀i,|w i|≤B:=not_not.mp (fun u=>s (Or.inl u))
  have wh:|(∑i,w i)/n|≤8*(B+1)*bandQ n p:=le_of_not_ge (fun u=>s (Or.inr u))
  have un:0≤bandMid n p b:=by linarith only [fit.mid]
  have sc:B*b₀≤b/4:=by linarith only [scale,tn]
  have mult(z:ℝ)(zn:0≤z):B*(b₀*√n/z)≤b*√n/z/4:=by
    calc _=(B*b₀)*(√n/z):=by ring
         _≤(b/4)*(√n/z):=mul_le_mul_of_nonneg_right sc (by positivity)
         _=_:=by ring
  have m:=protected_average g j a
  have hh:0≤bandH n p M b₀:=(abs_nonneg _).trans m
  have d:B*|(∑i,x i j)/n|≤bandMid n p b/4:=by
    have a₁:=(le_mul_of_one_le_left (sq_nonneg _) fit.mr).trans (fit.shift.trans (min_le_left ..))
    have a₂:B*bandH n p M b₀≤1:=by nlinarith only [a₁]
    exact (mul_le_mul_of_nonneg_left m bn).trans (a₂.trans (by linarith only [fit.mid]))
  have sw:|(∑i,w i)/n*((∑i,x i j)/n)|≤(bandTop n p b/4)/n:=by
    rw [abs_mul]
    exact (mul_le_mul wh m (abs_nonneg _) ((abs_nonneg _).trans wh)).trans fit.mean
  have raw:|(∑i,cut (bandMid n p b) (w i*x i j))/n|≤bandD n p M₁ b:=
    le_of_not_ge (fun u=>e ⟨j,Or.inl u⟩)
  simp_rw [proxy_eq b w a]
  exact center_transfer (X:=fun i=>x i j) (a:=bandMid n p b₀) (t:=bandTop n p b₀)
    (lo:=b₀*√n/((truncOrder (rate n p):ℝ)*logSize n p))
    (h:=1/((truncOrder (rate n p):ℝ)*logSize n p)) ((mem_keep ..).mp a) wb bn un fit.nested
    (mult _ (by positivity)) (mult _ (by positivity)) _ d sw raw le_rfl f fi fb

theorem proxy_difference (b:ℝ) (bn:0≤B) (g:x∉bandE n p M b₀) (s:w∉multE n p B)
    (j:Fin p) (a:j∈keepColumns b₀ x) (i:Fin n):
    |pairRows x w i j-bandProxy b₀ b x w i j|≤B*bandH n p M b₀:=by
  have wb:∀i,|w i|≤B:=not_not.mp (fun u=>s (Or.inl u))
  rw [proxy_eq b w a,pairRows,resample,mul_sub,sub_sub_cancel,abs_mul]
  exact mul_le_mul (wb i) (protected_average g j a) (abs_nonneg _) bn


/-- Pathwise transition from the uncentered product to the masked
first fit. The spectral and location checks involve the same rows. -/
theorem band_proxy_good [NeZero n] [NeZero p] (bn:0≤B) (kp:0<κ) (tp:0≤b₀) (bp:0<b)
    (hn:0≤M₁) (scale:b₀*(B+1)≤b/4) (r16:16≤R) (ar:2*(A+1)≤R)
    (fit:BandFits n p M M₁ κ B b₀ b R) (g:x∉bandE n p M b₀)
    (e:pairRows x w∉bandE n p M₁ b) (s:w∉multE n p B)
    (spect:pairRows x w∉⋃k∈Finset.Icc 1 (truncOrder (rate n p)),spectralFailure κ A (bandTop n p b) k):
    bandProxy b₀ b x w∉originalLinearBandBad M₁ (κ/4) B b R 0:=by
  let y:=bandProxy b₀ b x w
  let d:=bandH n p M₁ b
  let u:=bandMid n p b
  let v:=bandTop n p b
  have un:0≤u:=by unfold u;linarith only [fit.mid]
  have vn:0≤v:=un.trans fit.nested
  have dn:0≤d:=by unfold d bandH bandD bandMid bandTop bandQ;positivity
  have mean(j:Fin p) (a:j∈keepColumns b₀ x):|(∑i,y i j)/n|≤d:=
    proxy_means bn tp scale fit g e s j a id (fun _ _=>rfl) (by intro t;simp)
  have prot(j:Fin p)(a:j∈keepColumns b y):j∈keepColumns b₀ x:=
    ((proxy_mem bp.le b₀ x w j).mp a).1
  intro bad
  rcases bad with bad|⟨j,bad|⟨a,bad⟩⟩
  · obtain ⟨k,km,J,rt,θ,th,no⟩:=bad
    have old(j:Fin k):J j∈keepColumns b₀ x:=prot _ ((mem_keep ..).mpr (rt j))
    have spec:pairRows x w∉spectralFailure κ A v k:=fun b=>spect
      (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨km,b⟩⟩)
    have k1:1≤(k:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp km).1
    have ke:(k:ℝ)≤(truncOrder (rate n p):ℝ):=by exact_mod_cast (Finset.mem_Icc.mp km).2
    have rn:0≤R:=by linarith only [r16]
    have core:R*(k:ℝ)^2≤u^2:=(mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ke 2) rn).trans fit.core
    have near:=active_spec_transfer J (pairRows x w) y k1 ar vn
      (core.trans (pow_le_pow_left₀ un fit.nested 2)) spec
      (fun i j=>proxy_difference b bn g s _ (old j) i)
      ((le_mul_of_one_le_left (sq_nonneg _) fit.mr).trans (fit.shift.trans (min_le_left ..)))
      ((mul_le_mul_of_nonneg_right ke (sq_nonneg _)).trans (fit.shift.trans (min_le_right ..)))
    have small:d^2≤1:=(le_mul_of_one_le_left (sq_nonneg _) fit.mr).trans
      (fit.tiny.trans (min_le_left ..))
    have low:(k:ℝ)*d^2≤(κ/4)/8:=(mul_le_mul_of_nonneg_right ke (sq_nonneg _)).trans
      (fit.tiny.trans (min_le_right ..))
    apply no
    exact local_centered_band J y (by positivity) rn bn un fit.nested core near
      (fun j=>mean _ (old j)) small low (fun j i=>retained_observation_bound _ (rt j) i) θ
      (th.trans (by simp [sq_nonneg]))
  · apply not_lt.mpr _ bad
    by_cases a:j∈keepColumns b₀ x
    · exact proxy_means bn tp scale fit g e s j a (cut u) (fun t ht=>if_pos ht)
        (fun t=>by unfold cut;split <;> simp)
    · change |(∑i,cut u (bandProxy b₀ b x w i j))/n|≤d
      have high:¬|filler n p b|≤u:=not_le.mpr (filler_high n p bp.le).2
      simpa [proxy_out b w a,cut,high] using dn
  · exact (not_lt.mpr (mean j (prot j ((mem_keep ..).mpr a)))) bad

end OrdinaryWildThreeHalves.EvenFit.One
