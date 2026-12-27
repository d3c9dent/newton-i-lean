import CoulombR3.Section3.CoordinatesDirection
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


open SimpleGraph Sync Reduction.Blocks Layout
namespace Tree
variable {V : Set (Fin n)} {F M : SimpleGraph V} {z : V → V} {i j v w : V}
  {L : Layout V} {t : Pins.Times n} {root : V → ℝ}

def time (F : SimpleGraph V) (z : V → V) (t : Pins.Times n) (root : V → ℝ) (i : V) :=
  match next F z i with
  | none => root i
  | some j => t s(j.val,i.val)

/-- Negative times are used on the entering edge only. A pair is measured
at the projected entrance time, including when its head is a root. -/
def gauge (F M : SimpleGraph V) (z : V → V) (t : Pins.Times n) (root : V → ℝ) : Layout V :=
  ⟨next F z, fun i => match next F z i with
    | none => root i
    | some j => if M.Adj i j then PinMoment.pin (time F z t root j) else t s(j.val,i.val)⟩

structure Basis (L : Layout V) (F M : SimpleGraph V) (z : V → V) (t : Pins.Times n)
    (root : V → ℝ) : Prop extends Directed L F z where
  sub : M ≤ F
  mt : Matching M
  law : L = gauge F M z t root

theorem basis (ac : F.IsAcyclic) (ass : Assignment F z) (sub : M ≤ F) (mt : Matching M)
    (t : Pins.Times n) (root : V → ℝ) : Basis (gauge F M z t root) F M z t root :=
  ⟨⟨ac,ass,fun _ => rfl⟩,sub,mt,rfl⟩

namespace Basis
variable (h : Basis L F M z t root)
include h

lemma root_time (m : L.parent i = none) : L.clock i = root i := by
  rw [h.row] at m
  rw [h.law,gauge]
  simp only [m]

lemma other (m : L.parent i = some j) (ne : ¬M.Adj i j) :
    L.clock i = t s(j.val,i.val) := by
  rw [h.row] at m
  rw [h.law,gauge]
  simp [m,ne]

lemma pair_time (m : L.parent i = some j) (y : M.Adj i j) :
    L.clock i = L.anchor j := by
  have e : L.clock j = time F z t root j := by
    unfold time
    rw [← h.row]
    cases hj : L.parent j with
    | none => exact h.root_time hj
    | some k =>
      apply h.other hj
      intro a
      have x := h.mt _ _ _ y.symm a
      subst k
      exact (h.ord _ _ m).not_ge (h.ord _ _ hj).le
  have eq : L.clock i = PinMoment.pin (time F z t root j) := by
    rw [h.row] at m
    rw [h.law,gauge]
    simp [m,y]
  rw [eq,Layout.anchor,e]; rfl

lemma same (m : M.Adj i j) : L.anchor i = L.anchor j := by
  rcases h.join (h.sub m) with a|a
  · rw [Layout.anchor,h.pair_time a m]
    exact max_eq_left (le_max_right ..)
  symm
  rw [Layout.anchor,h.pair_time a m.symm]
  exact max_eq_left (le_max_right ..)

lemma rooted : L.Rooted M (ht F z) :=
  ⟨h.ord,h.mt,fun _ _ a => h.join (h.sub a),fun _ _ a => h.same a⟩

omit h in
lemma listed {H : Full n} (e : Sym2 H.verts)
    {A R : SimpleGraph H.verts} {L' : Layout H.verts} {u : H.verts → H.verts} {r : H.verts → ℝ}
    (b : Basis L' A R u t r) (mem : e ∈ A.edgeSet) (no : e ∉ R.edgeSet) :
    Twin.Listed L' t e := by
  rintro i j rfl
  change L'.Link i j (PinMoment.pin (t s(i.val,j.val)))
  rcases b.join (show A.Adj i j from mem) with q|q
  · exact .inl ⟨q,by rw [Layout.anchor,b.other q no,Sym2.eq_swap]; rfl⟩
  exact .inr ⟨q,by rw [Layout.anchor,b.other q (fun h => no (Adj.symm h))]; rfl⟩

lemma fits (ha : 0 ≤ a) (r : ∀ i, z i = i → root i ≤ a)
    (m : ∀ i j : V, F.Adj i j → t s(i.val,j.val) ≤ a) : L.Fits a := by
  have hit (i : V) : time F z t root i ≤ a := by
    unfold time
    rw [← h.row]
    cases w : L.parent i with
    | none => exact r i (h.root_iff.mp w)
    | some j => exact m j i (h.adj w)
  intro i
  apply max_le _ ha
  cases w : L.parent i with
  | none => rw [h.root_time w]; exact r i (h.root_iff.mp w)
  | some j =>
    by_cases b : M.Adj i j
    · rw [h.row] at w
      rw [h.law,gauge]
      simp only [w,b,↓reduceIte]
      exact max_le (hit j) ha
    rw [h.other w b]
    exact m j i (h.adj w)
end Basis
end Tree

end
end CoulombR3.Section3.Coordinates
