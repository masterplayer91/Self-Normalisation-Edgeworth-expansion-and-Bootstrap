import HD44.BlockPositive
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

theorem basis_lift (kp : 0 < κ) (pd : Q.PosDef) (el : elliptic Q κ)
    (fac : G*G.transpose = Q) (j : Fin p) :
    ∃ v : Vec p, (∀ i, G.mulVec v i = if i=j then 1 else 0) ∧ dot v v ≤ 1/κ := by
  obtain ⟨u,hu⟩ := pd.isUnit
  let y : Vec p := fun i => if i=j then 1 else 0
  let z := (↑(u⁻¹) : Mat p).mulVec y
  have zy : Q.mulVec z = y := by
    unfold z; rw [←hu,Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
  let h := G.transpose.mulVec z
  have e : G.mulVec h = y := by
    unfold h;rw [mulVec_mulVec,fac,zy]
  have eq : dot h h = dot z y := by
    change dotProduct h h = dotProduct z y
    conv_rhs => rw [←e,Matrix.dotProduct_mulVec]
    unfold h;rw [Matrix.mulVec_transpose]
  have b := el z
  rw [zy] at b
  have a := dot_nn (κ • z - y)
  rw [dot_sub,dot_sym (κ • z) (_-_),dot_sub,dot_sym y (_-_),dot_sub,
    dot_scale,dot_sym y (κ • z),dot_left,show dot y y = 1 by simp [y,dot,ite_mul]] at a
  refine ⟨h,congrFun e,?_⟩
  rw [eq,le_div_iff₀ kp];linarith only [a,mul_le_mul_of_nonneg_left b kp.le]

/-- In a block of k coordinates, perturb by R/(kD) in maximum norm.
Only this block of the matrix may change. -/
structure Chart (P : RowLaw p) (Q : Mat p) (I : Finset (Fin p)) (D R : ℝ) : Prop where
  sym : Q.IsHermitian
  near : CloseBlock P Q I D R

structure System (F Q : Mat p) (I : Finset (Fin p)) (D R κ : ℝ) where
  G : Mat p
  cov : G*G.transpose = Q
  row : ∀ j,(I.card:ℝ)*D^2*dot (G j-F j) (G j-F j) ≤ R^2/κ
  axis : Fin p → Vec p
  axis_lift : ∀ i j,G.mulVec (axis j) i = if i=j then 1 else 0
  axis_bound : ∀ j, dot (axis j) (axis j) ≤ 2/κ

theorem system_exists (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (ne : I.Nonempty)
    (cl : Chart P Q I (Dsize n p) R) (small : 2*R ≤ κ*Dsize n p) :
    Nonempty (System F Q I (Dsize n p) R κ) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec cl.sym dp cl.near small ne
  have hp : 0 < κ/2 := by positivity
  have pd := full_pd hp cl.sym el
  obtain ⟨G,e,w⟩ := close_factor kp law fac pd.posSemidef cl.near
  choose f fl fb using basis_lift hp pd el e
  refine ⟨⟨G,e,w,f,fun i j => fl j i,fun j => (fb j).trans_eq ?_⟩⟩
  field_simp

theorem System.move (sys : System F Q I (Dsize n p) R κ)
    (h : Vec p) (j : Fin p) (t : ℝ) (i : Fin p) :
    sys.G.mulVec (h+t • sys.axis j) i = sys.G.mulVec h i + if i=j then t else 0 := by
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,sys.axis_lift,smul_eq_mul]
  split <;> simp

theorem System.safe (sys : System F Q I (Dsize n p) R κ) (js : List (Fin p)) :
    Safe (2/κ) (js.map sys.axis) := by
  intro g hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg;exact sys.axis_bound j

end Counts
end HD44.Six
