import NewtonI.Dressed.Chart
import NewtonI.Sync.Graph
import NewtonI.Binary.Matching

/-! The nonlinear change of variables is needed on unions over prefixes.
For secants one can keep just a countable datum of the exterior initial
state. The actual exterior phases are fixed only when integrating a slice. -/
open MeasureTheory Set Function
open scoped Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
open Particles Timing
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {R S : Trial A} {e : Edge A.n} {V : Set (Fin A.n)}

abbrev Tags (n : ℕ) := Edge n → Bool × Bool × Cover.Key

def tagMap (A : Cover.Family) (V : Set (Fin A.n)) (ν : ℝ) (x : State A.n) : Tags A.n :=
  fun e => if e.l ∉ V ∧ e.r ∉ V then
    (decide (speedScale x e.l e.r ≤ (A.n:ℝ)^(-(1/3:ℝ)+ν)),
      decide (Edge.tiny x A.b e), A.key (Binary.select e.l e.r x)) else default

lemma tag_meas (A : Cover.Family) (V : Set (Fin A.n)) (ν : ℝ) :
    Measurable (tagMap A V ν) := by
  apply Measurable.of_eval
  intro e
  by_cases k : e.l ∉ V ∧ e.r ∉ V
  · have sm : Measurable (fun x : State A.n => speedScale x e.l e.r) := by
      unfold speedScale Pair.q diff CoulombR3.Section2.Particles.diff relV
      fun_prop
    have dm (r : ℝ) : Measurable (fun x : State A.n => decide (speedScale x e.l e.r ≤ r)) := by
      have he : (fun x : State A.n => decide (speedScale x e.l e.r ≤ r)) =
          (fun x => if speedScale x e.l e.r ≤ r then true else false) := by
        funext x
        split <;> rename_i he <;> simp [he]
      rw [he]
      exact Measurable.ite (measurableSet_le sm measurable_const) measurable_const measurable_const
    have pm : Measurable (Binary.select (n:=A.n) e.l e.r) := by
      apply Measurable.of_eval
      intro i
      fin_cases i
      · exact measurable_pi_apply _
      exact measurable_pi_apply _
    simp only [tagMap,ite_eq_left k]
    exact (dm _).prodMk ((dm _).prodMk (A.key_meas.comp pm))
  simp only [tagMap,ite_eq_right k]
  exact measurable_const

lemma tag_congr (A : Cover.Family) (V : Set (Fin A.n)) (ν : ℝ) {x y : State A.n}
    (h : ∀ i ∉ V, x i = y i) : tagMap A V ν x = tagMap A V ν y := by
  funext e
  by_cases k : e.l ∉ V ∧ e.r ∉ V
  · simp only [tagMap,ite_eq_left k,Edge.tiny,binary,speedScale,diff,
      CoulombR3.Section2.Particles.diff,relV,Binary.select,h _ k.1,h _ k.2]
    rfl
  simp [tagMap,k]

def ExteriorLabels (R S : Trial A) (V : Set (Fin A.n)) :=
  tagMap A V R.L.nu R.P.x = tagMap A V R.L.nu S.P.x

lemma ext_init (R S : Trial A) (V : Set (Fin A.n)) (h : ∀ i ∉ V, R.P.x i = S.P.x i) :
    R.ExteriorLabels S V := tag_congr A V _ h

lemma ExteriorLabels.at_edge (a : R.ExteriorLabels S V) (l : e.l ∉ V) (r : e.r ∉ V) :
    (R.G.Q e ≤ R.N^(-(1/3:ℝ)+R.L.nu) ↔ S.G.Q e ≤ R.N^(-(1/3:ℝ)+R.L.nu)) ∧
    (R.P.tiny e ↔ S.P.tiny e) ∧ A.key (R.seed e) = A.key (S.seed e) := by
  have z := congrFun a e
  simp only [tagMap,ite_eq_left (And.intro l r),Prod.mk.injEq] at z
  have h1 : R.G.Q e = speedScale R.P.x e.l e.r := R.P.pulseQ e.ne
  have h2 : S.G.Q e = speedScale S.P.x e.l e.r := S.P.pulseQ e.ne
  rw [h1,h2]
  have de {p q : Prop} [Decidable p] [Decidable q] (w : decide p = decide q) : p ↔ q := by
    have d : decide p = true ↔ decide q = true := by rw [w]
    simpa using d
  exact ⟨de z.1,de z.2.1,z.2.2⟩

lemma ExteriorLabels.on_pair (a : R.ExteriorLabels S V) {i j : Fin A.n}
    (hi : i ∉ V) (hj : j ∉ V) (hne : i ≠ j) :
    (R.label s(i,j)).l ∉ V ∧ (R.label s(i,j)).r ∉ V := by
  rw [label,edge_pair R.thre hne]
  rcases Edge.orientation hne with h|h <;> simp [h.1,h.2,hi,hj]

end
end NewtonI.Physical.Trial

