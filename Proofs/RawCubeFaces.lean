import FixedTrialCubeCrossing
import FullTail
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion
def sumN {n:ℕ}{Ω:Type*}(h:ℝ)(f:Ω→ℝ)(x:Fin n→Ω):ℝ:=h*∑i,f (x i)
def rawFaceSet {n:ℕ}{Ω:Type*}(h sg t:ℝ)(X:Ω→ℝ):Set (Fin n→Ω):=
  {x|t*sqrt (h^2*(∑i,(X (x i))^2))<sumN h (fun y=>sg*X y) x}
def trialRow {Ω:Type*}(h sg t:ℝ)(X:Ω→ℝ)(z:Ω):ℝ:=sg*X z-h*(t/2)*(X z^2-1)
def affineFaceSet {n:ℕ}{Ω:Type*}(h sg t:ℝ)(X:Ω→ℝ):Set (Fin n→Ω):=
  {x|t<sumN h (trialRow h sg t X) x}

theorem full_trial_crossing {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→ℝ)(xm:Measurable X)(four:MemLp (fun x=>X x^2-1) 2 μ)(sc:∫x,X x^2-1 ∂μ=0)
    {m l:ℕ}(hm:0<m)(hl:0<l)(h R sg t:ℝ),
    let f:=trialRow h sg t X;let β:=h^4*((m:ℝ)+l)*(∫x,(X x^2-1)^2 ∂μ)
    (h^2*((m:ℝ)+l)=1)→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀v:ℝ,b≤|v|→|v|≤R→‖Cramer.phi μ (fun y=>v*f y)‖≤ρ)→
    (Measure.pi (fun _:Fin (m+l)=>μ)).real (rawFaceSet h sg t X ∆ affineFaceSet h sg t X)≤
      4*β+2*C*(|t| *β+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨C,cp,cmp⟩:=fixed_trial_crossing bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ X xm four sc m l hm hl h R sg t f β nh ms ls bR mR lR gap
  have res:=cmp μ X xm four sc hm hl h R sg t true nh ms ls bR mR lR gap
  let spl:=PhysicalTail.splitRows (Ω:=Ω) (k:=m) (l:=l)
  let U(g:Ω→ℝ)(w:(Fin m→Ω)×(Fin l→Ω)):=h*(∑i,g (w.1 i))+h*(∑i,g (w.2 i))
  let V(w:(Fin m→Ω)×(Fin l→Ω)):=h^2*((∑i,(X (w.1 i))^2)+(∑i,(X (w.2 i))^2))
  let E:={w|t*sqrt (V w)<U (fun y=>sg*X y) w} ∆ {w|t<U f w}
  have split(g:Ω→ℝ)(z:Fin (m+l)→Ω):sumN h g z=U g (spl z):=by
    unfold sumN;rw [Fin.sum_univ_add];dsimp [U,spl,PhysicalTail.splitRows];ring
  have ve(z:Fin (m+l)→Ω):h^2*(∑i,(X (z i))^2)=V (spl z):=by rw [Fin.sum_univ_add];rfl
  have eq:rawFaceSet h sg t X ∆ affineFaceSet h sg t X=spl ⁻¹' E:=by
    ext x;simp only [rawFaceSet,affineFaceSet, E,Set.preimage_symmDiff,Set.mem_symmDiff,mem_setOf_eq,Set.mem_preimage,ve,split];rfl
  have fm:Measurable f:=by change Measurable (fun x=>sg*X x-h*(t/2)*(X x^2-1));fun_prop
  have um(g:Ω→ℝ)(mg:Measurable g):Measurable (U g):=by dsimp [U];fun_prop
  have eM:MeasurableSet E:=(measurableSet_lt (by dsimp [V];fun_prop) (um _ (measurable_const.mul xm))).symmDiff (measurableSet_lt measurable_const (um _ fm))
  rw [eq]
  exact ((PhysicalTail.splitRows_measure μ m l).measureReal_preimage eM.nullMeasurableSet).le.trans res

theorem within_half {n:ℕ}(hn:2≤n):
  let m:=n/2;let l:=n-m;let h:=(sqrt (n:ℝ))⁻¹
  m+l=n ∧ 0<m ∧ 0<l ∧ h^2*((m:ℝ)+l)=1 ∧ 1/2≤h*sqrt (m:ℝ) ∧ 1/2≤h*sqrt (l:ℝ) ∧
    (m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*(n:ℝ)⁻¹:=by
  intro m l h
  have mn:m+l=n:=by dsimp [m,l];omega
  have mp:0<m:=by dsimp [m];omega
  have lp:0<l:=by dsimp [m,l];omega
  have nM:n≤4*m:=by dsimp [m];omega
  have nL:n≤4*l:=by dsimp [l,m];omega
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have root(j:ℕ)(jp:0<j)(bound:n≤4*j):1/2≤h*sqrt (j:ℝ) ∧ (j:ℝ)⁻¹≤4*(n:ℝ)⁻¹:=by
    have jp':0<(j:ℝ):=by exact_mod_cast jp
    have bd:(n:ℝ)≤4*(j:ℝ):=by exact_mod_cast bound
    have rs:sqrt (n:ℝ)≤2*sqrt (j:ℝ):=by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1
      rw [mul_pow,sq_sqrt np.le,sq_sqrt jp'.le];linarith only [bd]
    constructor
    · dsimp [h];rw [←div_eq_inv_mul];exact (le_div_iff₀ (sqrt_pos.mpr np)).2 (by linarith)
    · rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ jp' np];linarith
  have sum: (m:ℝ)+l=(n:ℝ):=by exact_mod_cast mn
  exact ⟨mn,mp,lp,by dsimp [h];rw [sum,inv_pow,sq_sqrt np.le,inv_mul_cancel₀ np.ne'],
    (root m mp nM).1,(root l lp nL).1,by linarith only [(root m mp nM).2,(root l lp nL).2]⟩

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.full_trial_crossing
#print axioms SelfNormalized.EmpiricalCube.within_half
