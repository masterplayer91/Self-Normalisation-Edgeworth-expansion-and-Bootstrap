import SelfNormalized.Section821OneComparison
import SelfNormalized.Section816MeansWidths

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open RefitGram
variable {M₆:ℝ}

theorem center_six [NeZero n] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass6 P M κ U M₆) (j:Fin p):
    Charge (sample P n) (fun x=>∑i,(centeredDesign id x i j)^6) (128*M₆/n^2):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hh(i:Fin n):Charge (sample P n) (fun x=>x i j^6) M₆:=by
    have m:Section813.MeanLe (P:Measure (Vec p)) (fun y=>y j^6) M₆:=
      ⟨(data.2 j).1,(data.2 j).2⟩
    have z:=m.comp (sample_row_preserving P i)
    exact ⟨by fun_prop,fun _=>by positivity,z.integrable,z.le⟩
  have h:=(sum_charge (f:=fun i (x:Rows n p)=>x i j^6) hh).mul
    (by positivity:0≤128/(n:ℝ)^3)
  rw [show 128*M₆/n^2=128/(n:ℝ)^3*(n*M₆) by field_simp;ring]
  refine charge_mono h (by unfold centeredDesign;fun_prop) (fun _=>by positivity) ?_
  intro x
  let m:=(∑i,x i j)/(n:ℝ)
  have q:(n:ℝ)*m^6≤∑i,x i j^6:=by
    have z:=pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun i=>|x i j|) (fun _ _=>abs_nonneg _) 5
    simp only [card_univ,Fintype.card_fin,show 5+1=6 from rfl,Even.pow_abs (by decide:Even 6)] at z
    have e:=pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs (fun i=>x i j) univ) 6
    rw [Even.pow_abs (by decide:Even 6)] at e
    unfold m;rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (e.trans z) np.le).trans_eq (by ring)
  have aux(v:ℝ):(v-m)^6≤64*(v^6+m^6):=by
    have a:=abs_sub v m
    rw [←Even.pow_abs (by decide:Even 6) (v-m)]
    rcases le_total |v| |m| with u|u
    · have h:=pow_le_pow_left₀ (abs_nonneg _) (show |v-m|≤2*|m| by linarith) 6
      rw [mul_pow] at h;simp only [Even.pow_abs (by decide:Even 6)] at h ⊢
      linarith only [h,show 0≤v^6 by positivity]
    · have h:=pow_le_pow_left₀ (abs_nonneg _) (show |v-m|≤2*|v| by linarith) 6
      rw [mul_pow] at h;simp only [Even.pow_abs (by decide:Even 6)] at h ⊢
      linarith only [h,show 0≤m^6 by positivity]
  have s:=sum_le_sum (s:=univ) fun i _=>aux (x i j)
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  change (∑i,((x i j-m)/√n)^6)≤_
  simp only [div_pow,←sum_div,show (√(n:ℝ))^6=(n:ℝ)^3 by rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_sqrt np.le]]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [s,q]) (by positivity)

def c3 (x:Rows n p) (j l r:Fin p) (i:Fin n):=
  centeredDesign id x i j*centeredDesign id x i l*centeredDesign id x i r

def skewNoise (x:Rows n p) (w:Vec n) (j l r:Fin p):=∑i,c3 x j l r i*(w i^3-1)

theorem skew_variance [NeZero n] {P:ProbabilityMeasure (Vec p)} (wt:weightClass ν B)
    (match3:Matches ν) (data:dataClass6 P M κ U M₆) (j l r:Fin p):
    Charge ((sample P n).prod (sample ν n)) (fun z=>skewNoise z.1 z.2 j l r^2)
      ((B^3+1)^2*(384*M₆/n^2)):=by
  have g:Charge (sample P n) (fun x=>∑i,c3 x j l r i^2) (384*M₆/n^2):=by
    have h:=((center_six (n:=n) data j).add (center_six data l)).add (center_six data r)
    rw [show 384*M₆/n^2=128*M₆/n^2+128*M₆/n^2+128*M₆/n^2 by ring]
    refine charge_mono h (by unfold c3 centeredDesign;fun_prop) (fun _=>by positivity) ?_
    intro x;rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum;intro i _
    have aux(a b c:ℝ):(a*b*c)^2≤a^6+b^6+c^6:=by
      have pos:0≤(a^2+b^2+c^2)*((a^2-b^2)^2+(b^2-c^2)^2+(c^2-a^2)^2):=by positivity
      linarith only [pos,sq_nonneg (a*b*c)]
    exact aux ..
  let f:=fun z:ℝ=>z^3-1
  have fm:Measurable f:=by unfold f;fun_prop
  have b:∀ᵐ z ∂(ν:Measure ℝ),|f z|≤B^3+1:=by
    filter_upwards [wt.2.2] with z hz
    refine (abs_sub ..).trans (add_le_add ?_ abs_one.le)
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have i:Integrable f (ν:Measure ℝ):=(integrable_const (B^3+1)).mono'
    fm.aestronglyMeasurable (b.mono fun _ h=>by rw [Real.norm_eq_abs];exact h)
  have e:(∫z,f z ∂(ν:Measure ℝ))=0:=by
    have c:Integrable (fun z:ℝ=>z^3) (ν:Measure ℝ):=by
      rw [show (fun z:ℝ=>z^3)=f+(fun _:ℝ=>1) by funext x;simp [f]]
      exact i.add (integrable_const (1:ℝ))
    unfold f;rw [integral_sub c (integrable_const _),match3];simp
  have d:∀ᵐ z ∂(ν:Measure ℝ),f z^2≤(B^3+1)^2:=
    b.mono fun z h=>sq_le_sq.mpr (h.trans (le_abs_self _))
  have m:Integrable (fun z=>f z^2) (ν:Measure ℝ):=(integrable_const ((B^3+1)^2)).mono'
    (fm.pow_const _).aestronglyMeasurable (d.mono fun z h=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f z))] using h)
  have v:=(integral_mono_ae m (integrable_const _) d)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at v
  refine charge_prod (g.mul (sq_nonneg (B^3+1))) (by unfold skewNoise c3 centeredDesign;fun_prop)
    (fun _=>sq_nonneg _) ?_ ?_
  · intro x
    apply coord_bdd_integrable (C:=(∑i,|c3 x j l r i| *(B^3+1))^2) (by unfold skewNoise c3 centeredDesign;fun_prop)
    have bw:∀ᵐ w ∂sample ν n,∀i,|f (w i)|≤B^3+1:=ae_all_iff.mpr fun i=>coord_ae b i
    filter_upwards [bw] with w h
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)) 2
    intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  · intro x
    exact (weighted_sum_sq f fm b e (c3 x j l r)).le.trans ((mul_le_mul_of_nonneg_left v
      (by positivity)).trans_eq (mul_comm ..))

#print axioms skew_variance

end OrdinaryWildThreeHalves.EvenFit.One
