import CoulombR3.Section3.PlainManual
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

variable {r : Coordinates.Range} {bM : ℝ}

namespace Surveyed
variable (h : Surveyed B U r A d bM P)
include h

variable {H : Full n} {hn : 3 ≤ n} {c : ∀ x, (P x).cls = fun _ => 0}
    {s : X → Pins.Times n}

open Coordinates Coordinates.Range Coordinates.Replay Reduction.Blocks PinMoment
variable {i : ℕ} {F : SimpleGraph H.verts} {C : Finset (Sym2 H.verts)} {j' : Sym2 H.verts}

lemma pairsB (F : SimpleGraph H.verts) (i : ℕ) :
    Known fun x => F = r.blk H hn (c x) i := by
  have m (v w : H.verts) : Known fun x => (r.blk H hn (c x) i).Adj v w := by
    simp only [Coordinates.Range.blk,pairs_iff]
    by_cases t : H.Adj v w
    · have s : s(v.val,w.val) ∈ H.edgeSet := t
      exact (Known.const _).both (Known.le (h.scale_init (fixed_edge hn c s)) (h.number.pow_const _))
    simp only [t,false_and]; exact Known.const _
  exact (Known.all fun v => Known.all fun w =>
    (Known.const (F.Adj v w)).iff (m v w)).congr fun _ =>
      ⟨fun l => SimpleGraph.ext (funext fun u => funext fun v => propext (l u v)),fun e => by rw [e]; simp⟩

lemma generatedB (o : Coordinates.Range.Order H) (z : o.Sound r) (k i : ℕ) :
    Known fun x => Generated r B A k i hn (c x) o := by
  let q x := r.price B A k i H o.forest hn (c x)
  have t : Known fun x => o.Written (q x) := by
    have v := h.manualB (L:=o.blank) (T:=o.R) (F:=o.forest) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=0) (b₂:=o.π.outside.length) (Z:=o.π.core) (o.π.left.trans z.drop.sub)
    have w := h.manualB (L:=o.blank) (T:=o.R) (F:=o.forest) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=o.π.outside.length) (b₂:=o.π.count) (Z:=∅) (o.π.right.trans z.drop.sub)
    exact (v.both w).congr fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.outer,a.inner⟩⟩
  exact ((h.pairsB (hn:=hn) (c:=c) o.R i).both t).congr fun _ =>
    ⟨fun a => ⟨z,a.1,a.2⟩,fun a => ⟨a.pairs,a.record⟩⟩

lemma resultB (q : Branch H) (z : q.order.Sound r) (k i : ℕ) (m : Coordinates.Range.Mode H)
    (w : Known fun x => Honors B A hn (c x) q m) :
    Known fun x => Result r B A k i hn (c x) m q := by
  have s := Known.const (X:=X) (q.order.π.middle = Given H m ∧ q.deleted.Nodup ∧
    q.order.π.omitted = q.deleted.toFinset ∧ q.tree.IsTree)
  exact ((h.generatedB (hn:=hn) (c:=c) _ z k i).both (s.both w)).congr fun _ =>
    ⟨fun ⟨g,⟨u,v,w,t⟩,i⟩ => ⟨g,u,v,w,t,i⟩,
      fun a => ⟨a.gen,⟨a.choice,a.nd,a.eq,a.tree⟩,a.info⟩⟩

lemma matchesB (m : j' ∈ H.coe.edgeSet) (p : LocalTestParams) :
    Known fun x => matched B U p (edge H hn (c x) j') :=
  Known.le (h.number.pow_const _) (h.theta (fixed_edge hn c (embedded (edges_iff.mpr m))))

end Surveyed

end
end CoulombR3.Section3.FirstEquality
