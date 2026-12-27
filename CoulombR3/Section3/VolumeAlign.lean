import CoulombR3.Section3.VolumeDecode
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)}

lemma cast_zero (s : ℝ) (p : 0 ≤ s) (z : PhasePoint) : castPin s z = z := by
  simp [castPin,min_eq_right p]

lemma cast_neg (s : ℝ) (z : PhasePoint) : -castPin s (-z) = castPin s z := by
  simp [castPin,add_comm]

lemma align (u : q.order.Sound w) (o : Orientation q) (r : Rows q x) (e : Ed q)
    (f : e.val ∈ q.order.forest.edgeSet) (a : Raw o r v (scene q i v t₀ F₀ S₀) s P z₀) :
    let L := (scene q i v t₀ F₀ S₀).L
    let j := r.row e
    (if j = o.child e then z₀ j else -z₀ j) =
      castPin (L.clock j) (point (H:=H) P (o.child e) (o.father e) (L.anchor j)) := by
  intro L j
  unfold j
  rcases r.flip u o f with ⟨h,t⟩|⟨h,t⟩
  · have p : L.parent (o.child e) = some (o.father e) := t
    rw [h,ite_eq_left rfl,a.equal _ (Or.inr (by simp [t]))]
    unfold observed
    rw [L.child p]; rfl
  have p : L.parent (o.father e) = some (o.child e) := t
  have n : o.father e ≠ o.child e := (u.blank.adj t).ne.symm
  rw [h,ite_eq_right n,a.equal _ (Or.inr (by simp [t]))]
  change -castPin (L.clock _) (L.row _ _) = _
  rw [L.child p,← neg_sub,cast_neg]; rfl

lemma clocks (u : q.order.Sound w) (o : Orientation q) (r : Rows q x) (e : Ed q)
    (f : e.val ∈ q.order.forest.edgeSet)
    (j : (scene q i v t₀ F₀ S₀).Legal w) :
    let L := (scene q i v t₀ F₀ S₀).L
    if e.val ∈ q.order.R.edgeSet then
      L.clock (r.row e) = L.anchor (o.child e)
    else L.clock (r.row e) = v e := by
  intro L
  have a : putTimes q v s((o.child e).val,(o.father e).val) = v e := by
    rw [← put_eq v e]
    congr 1
    unfold label; rw [o.names]; rfl
  split
  · rename_i p
    rw [o.names] at p
    have m : q.order.R.Adj (o.child e) (o.father e) := p
    rcases r.flip u o f with ⟨l,h⟩|⟨l,h⟩
    · rw [l]; exact (j.tree.pair_time h m).trans (j.tree.same m).symm
    rw [l]; exact j.tree.pair_time h m.symm
  rename_i p
  rw [o.names] at p
  have m : ¬ q.order.R.Adj (o.child e) (o.father e) := p
  rcases r.flip u o f with ⟨l,h⟩|⟨l,h⟩
  · rw [l]; exact (j.tree.other h m).trans ((congrArg (putTimes q v) Sym2.eq_swap).trans a)
  rw [l]; exact (j.tree.other h (fun t => m t.symm)).trans a

end
end CoulombR3.Section3.TreeVolume
