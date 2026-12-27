import CoulombR3.Section3.SeedCode
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

set_option synthInstance.maxSize 3000
namespace Route
lemma order_pos (a : Route r H) : 0 < Fintype.card H.verts :=
  Fintype.card_pos_iff.mpr ⟨a.origin⟩

lemma sparsity (a : Route r H) :
    H.edgeSet.ncard ≤ (r.g+1)*Fintype.card H.verts := by
  have ct := (size_tree a.tree).1
  rw [← Set.fintypeCard_eq_ncard] at ct
  have sum := size_split a.span a.tree
  have f := a.small
  unfold rank at f
  have u := a.small
  have p := a.order_pos
  rw [add_mul,one_mul]
  have l := Nat.le_mul_of_pos_right r.g p
  omega

def overhead (r : Coordinates.Range) :=
  let L := 2^(r.g+1)
  let J := 4 + (4*(4+1)+L)
  Ticket.overhead r * (2 * (L * ((4+1)*(J+1)^r.J)))

theorem size (a : Route r H) : Size (Fintype.card H.verts) (overhead r) (Code r H) := by
  have p := a.order_pos
  have o : Size (Fintype.card H.verts) (r.g+1) (Fin (r.g+1)) := by
    rw [Size,Fintype.card_fin]
    exact Nat.le_self_pow p.ne' _
  have h : Fintype.card H.edgeSet ≤ (r.g+1)*Fintype.card H.verts := by
    rw [Set.fintypeCard_eq_ncard]; exact a.sparsity
  have c : Fintype.card H.coe.edgeSet ≤ (r.g+1)*Fintype.card H.verts := by
    rw [Set.fintypeCard_eq_ncard,coe_edgeSet_ncard]; exact a.sparsity
  have y := Size.masks c
  have x := Size.edges H.verts
  have j := (x.plus ((x.pair (x.opt p)).plus y p) p).opt p
  have z : Size (Fintype.card H.verts) 2 (Set H.verts) := Fintype.card_set.le
  have old : Size (Fintype.card H.verts) (Ticket.overhead r) (Ticket.Code r H) :=
    o.pair ((Size.nodes _).pair ((Size.masks h).pair (y.pair (y.pair
    (z.pair (((x.opt p).vec _).pair (j.vec _)))))))
  exact old.pair (z.pair (y.pair ((x.opt p).pair (j.vec _))))

theorem count (r : Coordinates.Range) (H : Full n) :
    Fintype.card (Route r H) ≤ overhead r ^ Fintype.card H.verts := by
  rcases isEmpty_or_nonempty (Route r H) with t|a
  · simp
  exact (Fintype.card_le_of_injective data data_inj).trans a.some.size
end Route

end
end CoulombR3.Section3.Specification
