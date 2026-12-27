import CoulombR3.Section3.CoordinatesShear
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

def put (V : Set (Fin n)) : Phases V →L[ℝ] State n :=
  ContinuousLinearMap.pi (fun i => if h : i ∈ V then ContinuousLinearMap.proj ⟨i,h⟩ else 0)

lemma put_on (v : V) (x : Phases V) : put V x v = x v := by
  simp [put,v.property]

lemma put_off (j : Fin n) (hj : j ∉ V) (x : Phases V) : put V x j = 0 := by
  simp [put,hj]

def takeIn (V : Set (Fin n)) : State n →L[ℝ] Phases V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val

lemma take_put (x : Phases V) : takeIn V (put V x) = x := funext fun v => put_on v x

/-- Fill just the vertices of the selected graph. -/
def fill (b : State n) (x : Phases V) : State n := (b - put V (takeIn V b)) + put V x

lemma fill_in (b : State n) (x : Phases V) (i : V) : fill b x i = x i := by
  rw [fill,Pi.add_apply,Pi.sub_apply,put_on,put_on]
  change b i - b i + x i = x i
  abel

lemma fill_out (b : State n) (x : Phases V) {j} (h : j ∉ V) : fill b x j = b j := by
  rw [fill,Pi.add_apply,Pi.sub_apply,put_off _ h,put_off _ h,sub_zero,add_zero]

lemma fill_deriv (b : State n) (x : Phases V) : HasFDerivAt (fill b) (put V) x :=
  (put V).hasFDerivAt.const_add _

lemma fill_smooth (b : State n) : ContDiff ℝ ∞ (fill (V:=V) b) :=
  contDiff_const.add (put V).contDiff

/-- One row per vertex. A root row reads the absolute phase. An incoming
edge reads the designated member relative to its parent. In a pair, the
other member has the same anchor and uses a within-pair row. -/
structure Layout (V : Set (Fin n)) where
  parent : V → Option V
  clock : V → ℝ

namespace Layout
variable (L : Layout V)

def anchor (v : V) := max (L.clock v) 0
def shift (v : V) := min (L.clock v) 0
def Fits (a : ℝ) := ∀ i, L.anchor i ≤ a

def prior (v : V) : State n →L[ℝ] PhasePoint :=
  match L.parent v with
  | none => 0
  | some p => ContinuousLinearMap.proj p.val

def row (v : V) : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj v.val - L.prior v

lemma root {v : V} (h : L.parent v = none) (z : State n) : L.row v z = z v := by
  simp [row,prior,h]

lemma child {v w : V} (h : L.parent v = some w) (z : State n) :
    L.row v z = z v - z w := by simp [row,prior,h]

def sample (ha : 0 ≤ a) : Path a (State n) →L[ℝ] Phases V :=
  ContinuousLinearMap.pi (fun i => (L.row i).comp (ContinuousMap.evalCLM ℝ (projIcc 0 a ha (L.anchor i))))

lemma read (ha : 0 ≤ a) (h : L.Fits a) (z : Path a (State n)) (i : V) :
    L.sample ha z i = L.row i (z ⟨L.anchor i,le_max_right _ _,h i⟩) := by
  change L.row i (curve ha z (L.anchor i)) = _
  rw [at_curve _ _ (show L.anchor i ∈ Icc 0 a from ⟨le_max_right _ _,h i⟩)]

def matrix (ha : 0 ≤ a) (A : Path a (Op (State n))) : Op (Phases V) :=
  (L.sample ha).comp ((solve ha A).comp (put V))

def unsheared (b : State n) (x : Phases V) : Phases V :=
  fun i => L.row i (run (fill b x) (L.anchor i))

def measure (b : State n) (x : Phases V) : Phases V := slide L.shift (L.unsheared b x)

lemma negative (b : State n) (x : Phases V) (i : V) (hi : L.clock i < 0) :
    L.measure b x i = ((L.row i (fill b x)).1 + L.clock i • (L.row i (fill b x)).2,
      (L.row i (fill b x)).2) := by
  have h : run (fill b x) 0 = fill b x := by
    by_cases e : 0 < (n:ℝ) ∧ fill b x ∈ safe 0
    · exact (run_spec e.1 e.2).1
    · rw [run,dite_eq_right e]
  rw [measure,slide_val]
  simp only [shift,unsheared,anchor,min_eq_left hi.le,max_eq_right hi.le,h]

lemma sampled (ha : 0 ≤ a) (h : L.Fits a) (b : State n) (hn : 0 < (n:ℝ))
    {x : Phases V} (hx : fill b x ∈ safe 0) :
    L.unsheared b x = L.sample ha (track a (fill b x)) := by
  funext i
  rw [read L ha h,track_apply hn hx]
  rfl

end Layout

end
end CoulombR3.Section3.Coordinates
