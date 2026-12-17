import RawTrialCoordinate
open MeasureTheory ProbabilityTheory Finset Real Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments ShiftedInversion
open PolynomialBandShift (Frame)

def upperAffineRow {Ω:Type*}{p:ℕ}(h t:ℝ)(X:Ω→Vec p)(y:Ω):Vec p:=fun j=>trialRow h 1 t (fun y=>X y j) y
def upperAffineSet {Ω:Type*}{p n:ℕ}(h t:ℝ)(X:Ω→Vec p):Set (Fin n→Ω):=
    {w|∀j:Fin p,h*(∑i,upperAffineRow h t X (w i) j)≤t}

/-- An identically zero observed column gives numerator zero and transformed
affine value t/2. Their decisions at t then agree for every real t. -/
theorem upper_raw_affine_subset {Ω:Type*}{p n:ℕ}[NeZero p](h t:ℝ)(hp:0<h)(sc:(n:ℝ)*h^2=1)(X:Ω→Vec p):
    {w:Fin n→Ω|maximum .upper (fun i=>X (w i))≤t} ∆ upperAffineSet h t X ⊆
      ⋃j:Fin p,(rawFaceSet h 1 t (fun y=>X y j) ∆ affineFaceSet h 1 t (fun y=>X y j)):=by
  classical
  intro w hw
  by_contra no
  have matchj(j:Fin p): w∈rawFaceSet h 1 t (fun y=>X y j) ↔ w∈affineFaceSet h 1 t (fun y=>X y j):=by
    have ng: w∉rawFaceSet h 1 t (fun y=>X y j) ∆ affineFaceSet h 1 t (fun y=>X y j):=fun e=>no (mem_iUnion.mpr ⟨j,e⟩)
    rw [Set.mem_symmDiff] at ng;tauto
  let rows:=fun i:Fin n=>X (w i)
  have good(j:Fin p):component rows j≤t ↔ h*(∑i,upperAffineRow h t X (w i) j)≤t:=by
    by_cases z:columnNorm rows j=0
    · have sq0:(∑i,(rows i j)^2)=0:=le_antisymm (Real.sqrt_eq_zero'.1 z) (sum_nonneg (fun _ _=>sq_nonneg _))
      have all(i:Fin n):X (w i) j=0:=by
        have b:=single_le_sum (s:=univ) (f:=fun i:Fin n=>(rows i j)^2) (fun v _=>sq_nonneg _) (mem_univ i)
        change (rows i j)^2 ≤ _ at b;rw [sq0] at b;change rows i j=0;exact sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))
      have affine:h*(∑i,upperAffineRow h t X (w i) j)=t/2:=by
        simp only [upperAffineRow,trialRow,all,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_sub,mul_neg,neg_neg,zero_add,sub_neg_eq_add,zero_sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        nlinarith only [congrArg (fun u:ℝ=>t*u) sc]
      rw [component_zero _ _ z,affine];constructor <;>intro v <;>linarith
    · have dp:0<columnNorm rows j:=lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm z)
      have root:sqrt (h^2*(∑i,(X (w i) j)^2))=h*columnNorm rows j:=by rw [sqrt_mul (sq_nonneg _),sqrt_sq hp.le];rfl
      have rel:=matchj j
      change (t*sqrt (h^2*(∑i,(X (w i) j)^2))<h*∑i,1*X (w i) j) ↔ t<h*(∑i,upperAffineRow h t X (w i) j) at rel
      rw [root] at rel;simp only [one_mul] at rel
      rw [show t*(h*columnNorm rows j)=h*(t*columnNorm rows j) by ring,mul_lt_mul_iff_of_pos_left hp] at rel
      rw [show component rows j=(∑i,X (w i) j)/columnNorm rows j from rfl,div_le_iff₀ dp];simpa only [not_lt] using not_congr rel
  have eqn: w∈{w:Fin n→Ω|maximum .upper (fun i=>X (w i))≤t}↔w∈upperAffineSet h t X:=by
    change maximum .upper rows≤t↔∀j,_
    rw [maximum_le_iff];simp only [coordScore];exact forall_congr' good
  rw [Set.mem_symmDiff] at hw;tauto

theorem fixed_upper_affine (p:ℕ)[NeZero p]{B M U b ρ κ K T:ℝ}(Tp:0≤T)(bp:0<b)(rp:0≤ρ)(rr:ρ<1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→Vec p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β → ∀t:ℝ, |t|≤T →
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    |P.real {w|maximum .upper (fun i=>X (w i))≤t}-P.real (upperAffineSet h t X)|≤C*β:=by
  obtain ⟨C,cp,good⟩:=model_trial_crossing p (B:=B) (M:=M) (U:=U) (κ:=κ) (K:=K) Tp bp rp rr
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  refine ⟨p*C,by positivity,?_⟩
  filter_upwards [good,eventually_ge_atTop 1] with n bound np
  intro Ω _ μ _ X r A q F β raw t ta h P
  have nn:0<(n:ℝ):=by exact_mod_cast np
  have sc:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt nn.le,mul_inv_cancel₀ nn.ne']
  let E:={w:Fin n→Ω|maximum .upper (fun i=>X (w i))≤t}
  let G:=upperAffineSet (n:=n) h t X
  let D:=fun j:Fin p=>rawFaceSet (n:=n) h 1 t (fun y=>X y j) ∆ affineFaceSet (n:=n) h 1 t (fun y=>X y j)
  have one(j):P.real (D j)≤C*β:=bound μ X r A F raw j 1 t (by norm_num) ta
  have both:P.real (E ∆ G)≤(p*C)*β:=by
    apply (measureReal_mono (upper_raw_affine_subset h t (inv_pos.mpr (sqrt_pos.mpr nn)) sc X)).trans
    apply (measureReal_iUnion_fintype_le D).trans
    exact (sum_le_sum (fun j _=>one j)).trans_eq (by simp [nsmul_eq_mul,mul_assoc])
  have inc:E⊆G∪(E ∆ G):=by intro x hx;by_cases g:x∈G;exact Or.inl g;exact Or.inr (Or.inl ⟨hx,g⟩)
  have inc':G⊆E∪(E ∆ G):=by intro x hx;by_cases g:x∈E;exact Or.inl g;exact Or.inr (Or.inr ⟨hx,g⟩)
  have left:=(measureReal_mono (μ:=P) inc).trans (measureReal_union_le ..)
  have right:=(measureReal_mono (μ:=P) inc').trans (measureReal_union_le ..)
  change |P.real E-P.real G|≤_;rw [abs_le];constructor <;>linarith
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.fixed_upper_affine
