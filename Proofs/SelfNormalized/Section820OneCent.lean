import SelfNormalized.Section820OneNorm
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def cutoff (x:Rows n p) (j:Fin p) (τ:ℝ):Finset (Fin n):=
  univ.filter (fun i=>√(logSize n p)/√(n:ℝ)*|x i j|≤τ)

def entryConst (B c:ℝ):=(B+1)/√c

theorem centred_bound {r a d X w N:ℝ} (bn:0≤B) (cp:0<c) (np:0<N) (rp:0<r)
    (h:c*N*(1+a^2+d^2)≤r^2) (wb:|w|≤B):
    |(w*X-a*w-d)/r| ≤ entryConst B c * (|X|+1)/√N:=by
  let H:=√(1+a^2+d^2)
  have hp:0<H:=by unfold H;positivity
  have h1:1≤H:=by unfold H;exact one_le_sqrt.mpr (by nlinarith)
  have ha:|a|≤H:=by rw [←sqrt_sq_eq_abs];unfold H;exact sqrt_le_sqrt (by nlinarith)
  have hd:|d|≤H:=by rw [←sqrt_sq_eq_abs];unfold H;exact sqrt_le_sqrt (by nlinarith)
  have br:√c*√N*H≤r:=by
    unfold H
    rw [←Real.sqrt_mul cp.le,←Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq rp.le)
  have yy:|w*X-a*w-d| ≤ (B+1)*H*(|X|+1):=by
    have z:|w*X-a*w-d| ≤ |w| * |X|+|a| * |w|+|d|:=by
      rw [←abs_mul,←abs_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine z.trans ?_
    have u:=mul_le_mul_of_nonneg_right wb (abs_nonneg X)
    have v:=mul_le_mul ha wb (abs_nonneg w) hp.le
    have t:=mul_le_mul_of_nonneg_right h1 (show 0≤B*|X| by positivity)
    linarith only [u,v,hd,t,mul_nonneg hp.le (abs_nonneg X)]
  rw [abs_div,abs_of_pos rp]
  refine (div_le_div_of_nonneg_right yy rp.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) br).trans_eq ?_
  unfold entryConst;field_simp <;> ring

theorem cutoff_size (x:Rows n p) (j:Fin p) {τ:ℝ} (tp:0<τ) (tu:τ≤1):
    (((cutoff x j τ)ᶜ.card:ℕ):ℝ) ≤ spikePrice x j/τ^3:=by
  let I:=(cutoff x j τ)ᶜ
  rw [le_div_iff₀ (by positivity)]
  have q:(I.card:ℝ)*τ^3=∑_i∈I,τ^3:=by simp
  rw [q]
  unfold spikePrice
  refine le_trans (sum_le_sum (s:=I) (g:=fun i=>min 1 ((√(logSize n p)/√(n:ℝ)*|x i j|)^3)) ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _=>by positivity))
  intro i hi
  have gt:τ<√(logSize n p)/√(n:ℝ)*|x i j|:=by simpa [I,cutoff] using hi
  exact le_min (pow_le_one₀ tp.le tu) (pow_le_pow_left₀ tp.le gt.le 3)

theorem scaled_rate [NeZero n][NeZero p]:
    (n:ℝ)*(√(logSize n p)/√(n:ℝ))^3=rate n p ∧
      √(logSize n p)/√(n:ℝ)≤rate n p:=by
  have d:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le d
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [rate_sqrt_form]
  constructor
  · field_simp
    rw [show √(logSize n p)^3=logSize n p*√(logSize n p) by rw [pow_succ,sq_sqrt dp.le], show √(n:ℝ)^3=(n:ℝ)*√(n:ℝ) by rw [pow_succ,sq_sqrt np.le]];ring
  · gcongr
    exact le_mul_of_one_le_left (sqrt_nonneg _) d

end OrdinaryWildThreeHalves.EvenFit.One
