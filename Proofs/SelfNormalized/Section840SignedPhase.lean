import SelfNormalized.Section840ChooseBase
/-! Tensor product transforms and trial vectors, with the product law
    used in the coverage theorem. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
set_option maxHeartbeats 5500000

open Calibration.Base (sample)
variable {α:Type*} [MeasurableSpace α] {p k n:ℕ}

def tensor (f:α→ℂ) (x:Fin n→α) := ∏i,f (x i)
def mean (P:ProbabilityMeasure α) (f:α→ℂ) := ∫y,f y ∂(P:Measure α)

theorem tensor_mean (n:ℕ) (P:ProbabilityMeasure α) (f:α→ℂ) :
    (∫x,tensor f x ∂sample P n)=(mean P f)^n := by
  let μ:Measure α:=P
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace α)
  have id:=@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>α) (fun _=>f) ms
    (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫x:Fin n→α,∏j,f (x j) ∂sample P n)=∏_:Fin n,mean P f at id
  simpa only [prod_const,card_univ,Fintype.card_fin] using id


def offset (h:Vec p→ℝ) (x:Rows n p):= (∑ i,h (x i))/(n:ℝ)
def signedRows (P:ProbabilityMeasure (Vec p)) (n:ℕ) (r:ℝ) :=
    (sample P n).map (fun x=>(r,x))
def bothRows (P:ProbabilityMeasure (Vec p)) (n:ℕ) :=
    signedRows P n 1 + signedRows P n (-1)

instance sign_finite (P:ProbabilityMeasure (Vec p)) (n:ℕ) (r:ℝ) :
    IsFiniteMeasure (signedRows P n r):=by unfold signedRows;infer_instance
instance both_finite (P:ProbabilityMeasure (Vec p)) (n:ℕ) :
    IsFiniteMeasure (bothRows P n):=by unfold bothRows;infer_instance

def trial (J:Fin k→Fin p) (s:ℝ) (R:Rows n p→ℝ) (z:ℝ × Rows n p) : Vec k :=fun j=>
  R z.2 + (z.1*(∑i,z.2 i (J j))/√n -s/2*(coordinateEmpiricalSquare (J j) z.2 - 1))

theorem trial_meas (J:Fin k→Fin p) (s:ℝ) {R:Rows n p→ℝ} (hm:Measurable R):
    Measurable (trial J s R):=by unfold trial coordinateEmpiricalSquare;fun_prop

def motion (h:Vec p→ℝ) (x:Rows n p):=√(logSize n p)*offset h x

theorem motion_meas (n:ℕ) {h:Vec p→ℝ} (hm:Measurable h):
    Measurable (motion h (n:=n)):=by unfold motion offset;fun_prop



#print axioms tensor_mean
#print axioms trial_meas
end OrdinaryWildThreeHalves.EvenFit.Motion
