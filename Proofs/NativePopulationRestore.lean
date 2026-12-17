import NativeRestore
import AdaptiveRelative
import FixedNativeFaces
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveRestore
open Experiments Specification ScalarMarked EndpointVariance FaceDeletion AdaptiveMarks PhysicalTail

/-- An upper bound on the actual affine tangent, at the fixed cutoff of the
original sample and at any admissible lower sample size. -/
def affineUpper (q M b ρ:ℝ):Prop:=
  ∃K B:ℝ,0<K ∧ 0<B ∧ ∀ᶠ τ:ℝ in atTop,∀{p n:ℕ}(P:RowLaw p)(j:Fin p)(r x h:ℝ),
    2≤n → (n:ℝ)*r^2=1 → 0<r → 2≤x → max 1 x≤h → r*h*τ=1 → momentBound P q M → standardRows P → projectedGap P 1 b ρ →
    let γ:=∫u:Vec p,(u j)^3 ∂(P:Measure _)
    let f:=fun y:Vec p=>r*truncate τ (y j)-r^2*x/2*((truncate τ (y j))^2-1)
    (n:ℝ)*K*τ^(-q)≤1 → (n:ℝ)*K* |γ|/τ^3≤1 →
    (array (P:Measure (Vec p)) n).real {z|x≤rowsum f z}≤B*Deletion.gaussianTail x

/-- Isolate the change in the two actual decisions caused by removing the
large observations, uniformly in the dimension of the ambient row. -/
theorem raw_clipped_from_upper {q M b ρ₀ ρ:ℝ} (q3:3≤q)(q4:q≤4)(m0:0≤M)(bc:0<b)
    (rn:0≤ρ₀)(rg:ρ₀<ρ)(r1:ρ<1)(tangentBound:affineUpper q M b ρ₀):
    ∃K B:ℝ,0<K ∧ 0<B ∧ ∀ᶠ τ:ℝ in atTop,∀{p n:ℕ}(P:RowLaw p)(j:Fin p)(r x h:ℝ)(weak:Bool),
    2≤n → (n:ℝ)*r^2=1 → 0<r → 0≤x → max 1 x≤h → r*h*τ=1 → momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let μ:=(P:Measure (Vec p)).map (fun y=>y j)
    let γ:=∫u:Vec p,(u j)^3 ∂(P:Measure _)
    let D:={y|exceed weak x y}
    (n:ℝ)*K*τ^(-q)≤1 → (n:ℝ)*K* |γ|/τ^3≤1 →
    (Deletion.iid μ n).real (decision D id ∆ decision D (truncate τ))≤B*Deletion.gaussianTail x*((n:ℝ)*τ^(-q)) :=by
  obtain ⟨Ks,Bs,sp,sb,sampled⟩:=tangentBound
  obtain ⟨Kt,Bt,tp,tb,nonlin⟩:=relative_tangent q3 q4 m0 bc rn rg r1
  let K:=1+Ks+Kt+4+4*exp 1*M
  have kp:0<K:=by dsimp [K];positivity
  have large:1≤K ∧ Ks≤K ∧ Kt≤K ∧ 4≤K ∧ 4*exp 1*M≤K:=by dsimp [K]; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [mul_nonneg (show (0:ℝ)≤4*exp 1 by positivity) m0]
  let U:=Bs+2*Bt
  have up:0<U:=by dsimp [U];positivity
  let G:=max centralFactor (4*exp 1*max centralFactor (2*U))
  have gp:0<G:=(show 0<4*exp 1*max centralFactor (2*U) by have p':0<max centralFactor (2*U):=(show 0<2*U by positivity).trans_le (le_max_right ..);positivity).trans_le (le_max_right ..)
  refine ⟨K,1+G*M,kp,by positivity,?_⟩
  filter_upwards [sampled,nonlin,eventually_ge_atTop (1:ℝ)] with τ st an τ1
  intro p n P j r x h weak n2 norm rp xn hb size mom std gap μ γ D es ws
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  have τp:0<τ:=by linarith
  have τq:0≤τ^(-q):=rpow_nonneg τp.le _
  have NN:0≤(n:ℝ):=Nat.cast_nonneg _
  have nr:τ^2*h^2=n:=by
    have eq:=congrArg (fun z:ℝ=>z^2) size
    dsimp at eq;linear_combination -(τ^2*h^2)*norm+(n:ℝ)*eq
  have mark:μ.real (marks τ)≤M*τ^(-q):=by
    dsimp only [μ];rw [map_measureReal_apply (measurable_pi_apply j) (show MeasurableSet (marks τ) from measurableSet_lt measurable_const measurable_id.abs)]
    rw [rpow_neg τp.le,←div_eq_mul_inv]
    change (P:Measure (Vec p)).real {x:Vec p|τ < |x j|}≤M/τ^q
    simpa using CutProjection.projection_deletion P {j} mom (by linarith : 0≤q) τp
  have mk:n*μ.real (marks τ)*(2*exp 1)≤1/2:=by
    have bound:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mark NN) (show 0≤2*exp 1 by positivity)
    have eq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left large.2.2.2.2 NN) τq
    nlinarith only [bound,eq,es]
  have child(k:ℕ)(kn:k≤n)(z:ℝ)(z2:2≤z)(cap:z≤sqrt k/τ):upper μ k (truncate τ) z≤U*Deletion.gaussianTail z:=by
    have zn:0≤z:=by linarith
    have pk:2≤k:=by
      have a:2≤sqrt k:=by have qq:2*τ≤sqrt k:=(mul_le_mul_of_nonneg_right z2 τp.le).trans ((le_div_iff₀ τp).mp cap);linarith
      have t:=pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) a 2;rw [sq_sqrt (Nat.cast_nonneg _)] at t;norm_num only [Nat.reducePow,OfNat.ofNat] at t;exact_mod_cast (show (2:ℝ)≤(k:ℝ) by linarith only [t])
    have pk':0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    let s:=(sqrt (k:ℝ))⁻¹;let H:=sqrt (k:ℝ)/τ
    have sp':0<s:=by dsimp [s];positivity
    have hn:(k:ℝ)*s^2=1:=by dsimp [s];rw [inv_pow,sq_sqrt pk'.le,mul_inv_cancel₀ pk'.ne']
    have sc:s*H*τ=1:=by dsimp [s,H];field_simp
    have big:max 1 z≤H:=max_le (by linarith) cap
    have subs(k0:ℝ)(kk:k0≤K)(kpos:0≤k0):(k:ℝ)*k0*τ^(-q)≤1:=(mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr kn) kk kpos NN) τq).trans es
    have signed(k0:ℝ)(kk:k0≤K)(kpos:0≤k0):(k:ℝ)*k0* |γ|/τ^3≤1:=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr kn) kk kpos NN) (abs_nonneg _)) (by positivity)).trans ws
    have sk:=st P j s z H pk hn sp' z2 big sc mom std gap (subs Ks large.2.1 sp.le) (signed Ks large.2.1 sp.le)
    have cr:=an P j s z H true pk hn sp' zn big sc mom std gap
      (by simpa only [mul_assoc] using subs Kt large.2.2.1 tp.le) (by have w:=signed 4 large.2.2.2.1 (by norm_num);convert w using 1 <;> ring)
    let f:=fun y:Vec p=>s*truncate τ (y j)-s^2*z/2*((truncate τ (y j))^2-1)
    let law:=array (P:Measure (Vec p)) k
    have lower:(k:ℝ)*τ^(-q)≤1:=by simpa using subs 1 large.1 (by norm_num)
    have bb:= signed 1 large.1 (by norm_num)
    have sq:((k:ℝ)*γ/τ^3)^2≤1:=by
      have a:|(k:ℝ)*γ/τ^3|≤1:=by simpa [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k),abs_of_pos τp] using bb
      simpa only [sq_abs] using (pow_le_one₀ (abs_nonneg _) a : |(k:ℝ)*γ/τ^3|^2≤1)
    have md:=PhysicalTail.signed_marginal (m:=k) P j false τ z
    change upper μ k (truncate τ) z=law.real {y|z≤Deletion.root (fun i=>truncate τ (y i j))} at md
    rw [md]
    haveI:IsProbabilityMeasure law:=Measure.pi.instIsProbabilityMeasure _
    have leq:=FixedDimension.abs_mass_le_cross law {y|z≤Deletion.root (fun i=>truncate τ (y i j))} {y|z≤rowsum f y}
    have dis:=abs_le.mp (leq.trans cr)
    apply le_trans (show _≤_+_ from sub_le_iff_le_add'.mp dis.2)
    dsimp [U];nlinarith only [sk,mul_le_mul_of_nonneg_left (add_le_add lower sq) (mul_nonneg tb.le (show 0≤Deletion.gaussianTail z from ENNReal.toReal_nonneg))]
  have stable:∀y<x,∀z<x,y∈D ↔ z∈D:=by
    intro y yy z zz;change exceed weak x y ↔ exceed weak x z
    cases weak <;> simp only [exceed,Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro hb <;> linarith
  cases n with
  | zero=>omega
  | succ m=>
    have raw:=native_restore μ τ1 xn ((le_max_right ..).trans hb) nr up.le mk child D stable
    apply raw.trans
    let tail:=Deletion.gaussianTail x
    have tn:0≤tail:=ENNReal.toReal_nonneg
    have pos:0≤G*(((m+1:ℕ):ℝ)*μ.real (marks τ)):=by positivity
    have mm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mark NN) gp.le) tn
    change G*(((m+1:ℕ):ℝ)*μ.real (marks τ))*tail≤(1+G*M)*tail*(((m+1:ℕ):ℝ)*τ^(-q))
    nlinarith only [mm,mul_nonneg tn (mul_nonneg NN τq)]

end SelfNormalized.AdaptiveRestore
