import CoulombR3.Section3.PlainData
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

variable {a : Ticket r g H}

def Size (m c : ℕ) (X : Type) [Fintype X] := Fintype.card X ≤ c^m
namespace Size
variable {X Y : Type} [Fintype X] [Fintype Y] {a b : ℕ}
lemma pair (x : Size m a X) (y : Size m b Y) : Size m (a*b) (X × Y) := by
  rw [Size,Fintype.card_prod,mul_pow]
  exact Nat.mul_le_mul x y
lemma plus (x : Size m a X) (y : Size m b Y) (p : 0 < m) : Size m (a+b) (X ⊕ Y) := by
  rw [Size,Fintype.card_sum]
  exact (Nat.add_le_add x y).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) p.ne')
lemma opt (x : Size m a X) (p : 0 < m) : Size m (a+1) (Option X) := by
  rw [Size,Fintype.card_option]
  exact (Nat.add_le_add x (one_pow _).symm.le).trans
    (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) p.ne')
lemma vec (x : Size m a X) (k : ℕ) : Size m (a^k) (Fin k → X) := by
  rw [Size,Fintype.card_fun,Fintype.card_fin,pow_right_comm]
  exact Nat.pow_le_pow_left x _
lemma masks (h : Fintype.card X ≤ a*m) : Size m (2^a) (Set X) := by
  rw [Size,Fintype.card_set,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) h
lemma nodes (X : Type) [Fintype X] : Size (Fintype.card X) 2 X :=
  Nat.lt_two_pow_self.le
lemma edges (X : Type) [Fintype X] : Size (Fintype.card X) 4 (Sym2 X) := by
  rw [Size,Sym2.card]
  refine (Nat.choose_le_pow _ _).trans ?_
  rw [show 4 = 2^2 from rfl,pow_right_comm]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
end Size

namespace Ticket
lemma order_pos (a : Ticket r g H) : 0 < Fintype.card H.verts :=
  Fintype.card_pos_iff.mpr ⟨a.x⟩

lemma sparsity (a : Ticket r g H) :
    H.edgeSet.ncard ≤ (r.g+1)*Fintype.card H.verts := by
  have ct := (size_tree a.tree).1
  rw [← Set.fintypeCard_eq_ncard] at ct
  have sum := size_split a.span a.tree
  have f := a.fixed
  unfold rank at f
  have u := a.small
  have p := a.order_pos
  rw [add_mul,one_mul]
  have l := Nat.le_mul_of_pos_right r.g p
  omega

def overhead (r : Coordinates.Range) :=
  let L := 2^(r.g+1)
  let J := 4 + (4*(4+1)+L)
  (r.g+1)*(2*(L*(L*(L*(2*((4+1)^(2*r.g)*(J+1)^r.J))))))

theorem size (a : Ticket r g H) : Size (Fintype.card H.verts) (overhead r) (Code r H) := by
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
  exact o.pair ((Size.nodes _).pair ((Size.masks h).pair (y.pair (y.pair
    (z.pair (((x.opt p).vec _).pair (j.vec _)))))))

theorem count (r : Coordinates.Range) (g : ℕ) (H : Full n) :
    Fintype.card (Ticket r g H) ≤ overhead r ^ Fintype.card H.verts := by
  rcases isEmpty_or_nonempty (Ticket r g H) with t|a
  · simp
  exact (Fintype.card_le_of_injective data data_inj).trans a.some.size
end Ticket

end
end CoulombR3.Section3.FirstEquality
