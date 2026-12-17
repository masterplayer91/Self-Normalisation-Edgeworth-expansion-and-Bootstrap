import CubeFittedEndpoint
noncomputable section
open MeasureTheory Real Set Matrix Finset
open scoped BigOperators Matrix
namespace SelfNormalized.EmpiricalCube
open Experiments Specification

def leftRadius {Ω} [MeasurableSpace Ω] (μ:Measure Ω) (X:Ω→ℝ) (a:ℝ) :=
  sInf {t:ℝ | a≤μ.real {z|X z≤t}}

/-- Coupling comparison for lower quantiles, without any density or
differentiability assumption on the underlying maxima. -/
theorem radius_coupling {Ω} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) {a e:ℝ} (ap:0<a) (ep:0≤e) (e1:e<1) (xn:∀z,0≤X z) (yn:∀z,0≤Y z)
    (finite:∃t,a≤μ.real {z|X z≤t}) (couple:∀z, |Y z-X z|≤e*X z) :
    |leftRadius μ Y a-leftRadius μ X a|≤e*leftRadius μ X a:=by
  let S (V:Ω→ℝ):Set ℝ:={t|a≤μ.real {z|V z≤t}}
  have nn (V:Ω→ℝ) (vn:∀z,0≤V z) (t:ℝ) (ts:t∈S V):0≤t:=by
    by_contra! bad
    have n : {z|V z≤t}=∅:=by ext z; simp [not_le_of_gt (bad.trans_le (vn z))]
    change a ≤ μ.real {z|V z≤t} at ts;rw [n,measureReal_empty] at ts;linarith
  have lb (V:Ω→ℝ)(vn:∀z,0≤V z):BddBelow (S V):=⟨0,fun t=>nn V vn t⟩
  have lo (z): (1-e)*X z≤Y z:=by have v:=(abs_le.mp (couple z)).1;linarith
  have up (z):Y z≤(1+e)*X z:=by have v:=(abs_le.mp (couple z)).2;linarith
  have ep':0<1+e:=by linarith
  have em':0<1-e:=by linarith
  have forward {t:ℝ} (hs:t∈S X):(1+e)*t∈S Y:=
    hs.trans (measureReal_mono (μ:=μ) (show {z|X z≤t}⊆{z|Y z≤(1+e)*t} from
      fun z hz=>(up z).trans (mul_le_mul_of_nonneg_left hz ep'.le)))
  have back {t:ℝ} (hs:t∈S Y):t/(1-e)∈S X:=
    hs.trans (measureReal_mono (μ:=μ) (show {z|Y z≤t}⊆{z|X z≤t/(1-e)} from
      fun z hz=>(le_div_iff₀ em').mpr (by simpa only [mul_comm (X z)] using (lo z).trans hz)))
  obtain ⟨t,ht⟩:=finite
  have yfin:(S Y).Nonempty:=⟨_,forward (show t∈S X from ht)⟩
  have low:(1-e)*sInf (S X)≤sInf (S Y):=by
    apply le_csInf yfin;intro t tt
    have pr:=(le_div_iff₀ em').mp (csInf_le (lb X xn) (back tt))
    linarith
  have high:sInf (S Y)≤(1+e)*sInf (S X):=by
    rw [mul_comm (1+e),←div_le_iff₀ ep']
    apply le_csInf (show (S X).Nonempty from ⟨_,ht⟩);intro t tt
    exact (div_le_iff₀ ep').mpr (by simpa only [mul_comm t] using csInf_le (lb Y yn) (forward tt))
  change |sInf (S Y)-sInf (S X)|≤e*sInf (S X)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def energy {p:ℕ}(c:Vec p) : ℝ:=∑j,(c j)^2
def shrink {p:ℕ}(c:Vec p) : ℝ := 1/(1+sqrt (1-energy c))
def fittedFactor {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(d c:Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j=>(A i j-shrink c*d i*c j)/sqrt (1-(d i)^2)

theorem shrink_id {p:ℕ}(c:Vec p)(sm:energy c≤1):
    0≤shrink c ∧ shrink c≤1 ∧ 2*shrink c-(shrink c)^2*energy c=1:=by
  have rt:=Real.sq_sqrt (sub_nonneg.mpr sm)
  have pos:0<1+√(1-energy c):=by positivity
  refine ⟨by unfold shrink; positivity,?_,?_⟩
  · unfold shrink;apply (div_le_iff₀ pos).mpr;linarith [sqrt_nonneg (1-energy c)]
  · unfold shrink;field_simp;nlinarith only [rt]

/-- The post-update Gaussian factor has exactly the centered correlation
matrix given by subtracting d*d' and dividing the resulting scales. -/
theorem fitted_gram {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(d c:Vec p)
    (image:A *ᵥ c=d) (sm:energy c≤1) (i j:Fin p) :
    ∑l,fittedFactor A d c i l * fittedFactor A d c j l =
      ((∑l,A i l*A j l)-d i*d j)/(sqrt (1-(d i)^2)*sqrt (1-(d j)^2)):=by
  have di:(∑ l,A i l*c l)=d i:=congrFun image i
  have dj:(∑ l,A j l*c l)=d j:=congrFun image j
  unfold fittedFactor
  simp_rw [div_mul_div_comm]
  rw [←Finset.sum_div]
  congr 1
  calc _= (∑l,A i l*A j l)-shrink c*d j*(∑l,A i l*c l)-shrink c*d i*(∑l,A j l*c l)+
            (shrink c)^2*d i*d j*energy c:=by
          unfold energy; simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib];apply sum_congr rfl;intro l _;ring
       _=_:=by rw [di,dj];linear_combination -(d i*d j)*(shrink_id c sm).2.2

theorem energy_upper {p:ℕ}(c:Vec p):energy c≤p*‖c‖^2:=by
  have h:=sum_le_sum (s:=univ) (fun j _=>show (c j)^2≤‖c‖^2 from by
    have e:|c j|≤‖c‖:=norm_le_pi_norm c j;simpa using (pow_le_pow_left₀ (abs_nonneg _) e 2))
  simpa [energy] using h

theorem gaussian_dot_bound {p:ℕ} (c x:Vec p) : |∑l,c l*x l| ≤ p*‖c‖*‖x‖:=by
  have h:∀j,|c j*x j|≤‖c‖*‖x‖:=fun j=>by
    rw [abs_mul];exact mul_le_mul (norm_le_pi_norm c j) (norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) fun j _=>h j).trans_eq (by simp;ring))

end SelfNormalized.EmpiricalCube
