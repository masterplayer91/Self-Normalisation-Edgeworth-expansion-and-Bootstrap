import SelfNormalized.Section820BandLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

/-- The raw and centered first-stage rows can differ at the clipping
threshold in at most one position of an originally retained column.
On all other rows the centering shift can be summed with its sign. -/
theorem center_transfer [NeZero n] {X w:Vec n} {a t u v lo h H d:ℝ}
    (rt:¬omitted X lo a t h) (cap:∀i,|w i|≤B) (bn:0≤B)
    (un:0≤u) (uv:u≤v) (au:B*a≤u/4) (tv:B*t≤v/4)
    (m:ℝ) (sm:B*|m|≤u/4)
    (sw:|(∑i,w i)/n*m|≤(v/4)/n)
    (raw:|(∑i,cut u (w i*X i))/n|≤d)
    (hd:d+v/n≤H)
    (f:ℝ→ℝ) (fi:∀x,|x|≤u→f x=x) (fb:∀x,|x-f x|≤|x|):
    |(∑i,f (w i*(X i-m)))/n|≤H:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let e:=fun i=>f (w i*(X i-m))-cut u (w i*X i)+w i*m
  have count:(∑i,hit a (X i))≤1:=by
    have lt:(∑i,hit a (X i))<2:=lt_of_not_ge fun b=>rt (Or.inr (Or.inl b))
    rw [hit_total] at lt ⊢
    have ht:((univ.filter fun i=>a< |X i|).card)<2:=by exact_mod_cast lt
    exact_mod_cast (Nat.le_of_lt_succ ht)
  have point(i):|e i|≤(3*v/4)*hit a (X i):=by
    have mcap:|w i*m|≤u/4:=by
      rw [abs_mul];exact (mul_le_mul_of_nonneg_right (cap i) (abs_nonneg _)).trans sm
    have dif:|w i*(X i-m)|≤|w i*X i|+u/4:=by
      rw [mul_sub];exact (abs_sub ..).trans (add_le_add le_rfl mcap)
    by_cases smi: |X i|≤a
    · have zu:|w i*X i|≤u/4:=by
        rw [abs_mul];exact (mul_le_mul (cap i) smi (abs_nonneg _) bn).trans au
      have yu:|w i*(X i-m)|≤u:=by linarith only [dif,zu,un]
      have u':|w i*X i|≤u:=by linarith only [zu,un]
      unfold e
      rw [fi _ yu,cut,if_pos u']
      have eq:w i*(X i-m)-w i*X i+w i*m=0:=by ring
      simp [eq,hit,not_lt.mpr smi]
    · have hi:=retained_observation_bound X rt i
      have zv:|w i*X i|≤v/4:=by
        rw [abs_mul];exact (mul_le_mul (cap i) hi (abs_nonneg _) bn).trans tv
      have yv:|w i*(X i-m)|≤v/2:=by linarith only [dif,zv,uv]
      have cr:|w i*X i-cut u (w i*X i)|≤v/4:=by
        unfold cut;split
        · rw [sub_self,abs_zero];linarith only [un,uv]
        · rwa [sub_zero]
      have eq:e i=(w i*X i-cut u (w i*X i))-(w i*(X i-m)-f (w i*(X i-m))):=by
        unfold e;ring
      rw [eq,hit,if_pos (lt_of_not_ge smi),mul_one]
      exact (abs_sub ..).trans ((add_le_add cr ((fb _).trans yv)).trans_eq (by ring))
  have err:|(∑i,e i)/n|≤(3*v/4)/n:=by
    rw [abs_div,abs_of_pos np]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) np.le
    apply (sum_le_sum (s:=univ) (fun i _=>point i)).trans
    rw [←mul_sum]
    exact mul_le_of_le_one_right (by linarith only [un,uv]) count
  have eq:(∑i,f (w i*(X i-m)))/n=
      (∑i,e i)/n+((∑i,cut u (w i*X i))/n-(∑i,w i)/n*m):=by
    unfold e;rw [sum_add_distrib,sum_sub_distrib,←sum_mul];ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add err ((abs_sub ..).trans (add_le_add raw sw))).trans
    ((show (3*v/4)/n+(d+(v/4)/n)=d+v/n by ring).le.trans hd))

end OrdinaryWildThreeHalves.EvenFit.One
