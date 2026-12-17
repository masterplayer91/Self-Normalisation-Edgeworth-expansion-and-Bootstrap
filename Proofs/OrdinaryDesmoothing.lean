import EmpiricalLabelledShift
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification
/-- Smoothing a distribution function means adding independent noise to the sampled vector. -/
def noisy {p:ℕ}(ν:Measure (Vec p))(h:ℝ)(F:Vec p→ℝ)(t:Vec p):ℝ:=∫u,F (t-h • u) ∂ν

/-- A finite-sample additive-noise smoothing inequality on lower orthants, valid
also for arbitrarily atomic measured laws. It pays the Gaussian Lipschitz constant,
not an unknown anticoncentration rate for the tested law. -/
theorem desmooth {p:ℕ}(ν:Measure (Vec p))[IsProbabilityMeasure ν]{h d L E:ℝ}
    (h0:0≤h)(d0:0≤d)(l0:0≤L)(inu:Integrable (fun u:Vec p=>‖u‖) ν)
    (F G:Vec p→ℝ)(mf:Measurable F)(mg:Measurable G)(f01:∀t,F t∈Icc (0:ℝ) 1)
    (g01:∀t,G t∈Icc (0:ℝ) 1)(mono:Monotone F)
    (glip:∀s t,|G s-G t|≤L*‖s-t‖)(smooth:∀t,|noisy ν h F t-noisy ν h G t|≤E)
    (good:ν.real {u:Vec p| d<‖u‖}<1/2):
    ∀t,|F t-G t|≤(E+L*h*(d+∫u:Vec p,‖u‖ ∂ν))/(1-2*ν.real {u:Vec p|d<‖u‖}):=by
  classical
  let H:=fun t:Vec p=>|F t-G t|
  let D:=sSup (Set.range H)
  have bounded:BddAbove (Set.range H):=by
    refine ⟨1,?_⟩;rintro _ ⟨t,rfl⟩;dsimp [H];rw [abs_le];constructor <;> linarith [(f01 t).1,(f01 t).2,(g01 t).1,(g01 t).2]
  have point(t):|F t-G t|≤D:=le_csSup bounded (Set.mem_range_self t)
  have dp:0≤D:=(abs_nonneg (F 0-G 0)).trans (point 0)
  let A: Set (Vec p):={u|d<‖u‖}
  have ma:MeasurableSet A:=measurableSet_lt measurable_const measurable_id.norm
  let b:=ν.real A
  let J:=∫u:Vec p,‖u‖ ∂ν
  have db:0<1-2*b:=by dsimp only [b,A];linarith
  have fn (f:Vec p→ℝ)(m:Measurable f)(bounds:∀x,f x∈Icc (0:ℝ) 1)(z:Vec p):
      Integrable (fun u:Vec p=>f (z-h • u)) ν:=by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' (m.comp (measurable_const.sub (measurable_const.smul measurable_id))).aestronglyMeasurable
    filter_upwards with u;change |f (z-h • u)|≤1;rw [abs_of_nonneg (bounds _).1];exact (bounds _).2
  let budget:=fun u:Vec p=>L*h*(d+‖u‖)+A.indicator (fun _=>2*D) u
  have ib:Integrable budget ν:=(((integrable_const d).add inu).const_mul _).add ((integrable_const _).indicator ma)
  have eb:(∫u,budget u ∂ν)=L*h*(d+J)+2*D*b:=by
    have i1:Integrable (fun u:Vec p=>L*h*(d+‖u‖)) ν:=((integrable_const d).add inu).const_mul _
    have i2:Integrable (A.indicator (fun _=>2*D)) ν:=(integrable_const _).indicator ma
    dsimp only [budget];rw [integral_add i1 i2,
      integral_const_mul,integral_add (integrable_const d) inu,integral_const,integral_indicator_const _ ma]
    simp [J,b,smul_eq_mul,mul_comm]
  let δ:Vec p:=fun _=>h*d
  have normδ:‖δ‖≤h*d:=(pi_norm_le_iff_of_nonneg (mul_nonneg h0 d0)).2 (fun i=>by simp only [δ,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 d0),le_refl])
  have coord(i)(u:Vec p):|u i|≤‖u‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  have shift(t u:Vec p)(plus:Bool):
    let z:= if plus then t+δ else t-δ
    let s:=z-h • u
    ‖s-t‖≤h*(d+‖u‖) ∧ (u∉A→if plus then t≤s else s≤t):=by
    cases plus with
    | true =>
      simp only [Bool.true_eq,if_true];change ‖t+δ-h • u-t‖≤_ ∧ _
      constructor
      · rw [show t+δ-h • u-t=δ-h • u by abel]
        apply (norm_sub_le ..).trans;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,mul_add];linarith
      · intro hu i;have c:‖u‖≤d:=le_of_not_gt hu
        change t i≤t i+h*d-h*u i
        linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((coord i u).trans c)) h0]
    | false =>
      simp only [Bool.false_eq_true,if_false];change ‖t-δ-h • u-t‖≤_ ∧ _
      constructor
      · rw [show t-δ-h • u-t= -δ-h • u by abel]
        apply (norm_sub_le ..).trans;rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,mul_add];linarith
      · intro hu i;have c:‖u‖≤d:=le_of_not_gt hu
        change t i-h*d-h*u i≤t i
        linarith only [mul_le_mul_of_nonneg_left (neg_le.mp ((abs_le.mp ((coord i u).trans c)).1)) h0]
  have one(t:Vec p)(plus:Bool):
      (if plus then F t-G t else G t-F t)≤E+L*h*(d+J)+2*D*b:=by
    let z:=if plus then t+δ else t-δ
    let ff:=fun u:Vec p=>F (z-h • u);let gg:=fun u:Vec p=>G (z-h • u)
    let w:=fun u=>if plus then ff u-gg u else gg u-ff u
    have iw:Integrable w ν:=by cases plus <;> dsimp [w,ff,gg] <;> first | exact (fn F mf f01 z).sub (fn G mg g01 z) | exact (fn G mg g01 z).sub (fn F mf f01 z)
    have ew:(∫u,w u ∂ν)≤E:=by
      cases plus with
      | true =>
        dsimp [w,ff,gg];rw [integral_sub (fn F mf f01 z) (fn G mg g01 z)]
        exact (le_abs_self _).trans (smooth z)
      | false =>
        dsimp [w,ff,gg];rw [integral_sub (fn G mg g01 z) (fn F mf f01 z)]
        have S:= (abs_le.mp (smooth z)).1;unfold noisy at S;linarith only [S]
    have major(u:Vec p):(if plus then F t-G t else G t-F t)≤w u+budget u:=by
      have sh:=shift t u plus
      have vary:|G (z-h • u)-G t|≤L*h*(d+‖u‖):=(glip _ _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left sh.1 l0)
      by_cases a:u∈A
      · have tg:=abs_le.mp (point t);have zg:=abs_le.mp (point (z-h • u))
        have non:0≤ L*h*(d+‖u‖):=by positivity
        cases plus <;> simp only [w,budget,ff,gg,Set.indicator_of_mem a,Bool.false_eq_true,if_false,Bool.true_eq,if_true] <;> linarith
      · have ord:=sh.2 a;have var:=abs_le.mp vary
        cases plus with
        | true => have hm:=mono ord;simp only [w,ff,gg,budget,Set.indicator_of_not_mem a,Bool.true_eq,if_true,add_zero];linarith
        | false => have hm:=mono ord;simp only [w,ff,gg,budget,Set.indicator_of_not_mem a,Bool.false_eq_true,if_false,add_zero];linarith
    have I:=integral_mono (integrable_const (μ:=ν) (if plus then F t-G t else G t-F t)) (iw.add ib) major
    change (∫_ : Vec p,(if plus then F t-G t else G t-F t) ∂ν) ≤ ∫u,w u+budget u ∂ν at I
    rw [integral_const,integral_add iw ib,eb] at I
    simpa only [measureReal_univ_eq_one,one_smul] using (I.trans (by linarith only [ew]))
  have sd:D≤E+L*h*(d+J)+2*D*b:=by
    apply csSup_le (Set.range_nonempty H);rintro _ ⟨t,rfl⟩
    rw [show H t=|F t-G t| by rfl,abs_le]
    have p:=one t true;have m:=one t false;simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false] at *;constructor <;> linarith
  intro t;apply (point t).trans
  apply (le_div_iff₀ db).2;linarith only [sd]
end SelfNormalized.OrdinaryCLT
