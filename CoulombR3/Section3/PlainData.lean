import CoulombR3.Section3.PlainRecords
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


lemma congrArg₃ {X Y Z W : Type} (f : X → Y → Z → W)
    {x x' : X} {y y' : Y} {z z' : Z} (a : x = x') (b : y = y') (c : z = z') :
    f x y z = f x' y' z' := by subst_vars; rfl

namespace Ticket
abbrev Code (r : Coordinates.Range) (H : Full n) :=
  Fin (r.g+1) × H.verts × Set H.edgeSet × Set H.coe.edgeSet ×
    Set H.coe.edgeSet × Set H.verts × Start.Listing H.verts (2*r.g) ×
    (Fin r.J → Option (ActionCode H))

def data (a : Ticket r g H) : Code r H :=
  (⟨a.i,Nat.lt_succ_of_le a.slot⟩,a.x,restrictBits _ a.F,restrictBits _ a.S,
    restrictBits _ a.q.order.R.edgeSet,{x | a.q.order.z x = x},
    serial a.q.deleted _ id,serial a.q.order.π.outside _ (actionCode H))

lemma length (a : Ticket r g H) : a.q.deleted.length ≤ 2*r.g := by
  have t := a.sound.drop.size
  rw [a.eq,List.toFinset_card_of_nodup a.nd] at t
  exact_mod_cast t

lemma outside (a : Ticket r g H) : a.q.order.π.outside.length ≤ r.J :=
  (Nat.le_add_right ..).trans a.sound.drop.len

lemma paired (a : Ticket r g H) : a.q.order.R.edgeSet ⊆ H.coe.edgeSet :=
  edgeSet_mono (a.sound.sub.trans (a.sub.trans a.span))

lemma extensional {a d : Ticket r g H} (q : a.q = d.q) (i : a.i = d.i)
    (x : a.x = d.x) (F : a.F = d.F) (S : a.S = d.S) : a = d := by
  cases a; cases d; simp only at q i x F S
  subst_vars; rfl

theorem data_inj : Injective (data (r:=r) (g:=g) (H:=H)) := by
  intro a d v
  simp only [data,Prod.mk.injEq,Fin.mk.injEq] at v
  obtain ⟨hi,hx,hf,hs,hr,hz,hd,hm⟩ := v
  apply extensional _ hi hx (bits_inj a.dist d.dist hf) (bits_inj a.main d.main hs)
  have he := serial_inj a.length d.length (fun _ _ _ _ e => e) hd
  have hw := serial_inj a.outside d.outside (action_inj
    (a.q.order.π.left.trans a.sound.drop.sub)
    (d.q.order.π.left.trans d.sound.drop.sub)) hm
  have hp : a.q.order.π = d.q.order.π :=
    congrArg₃ Plan.mk hw (a.middle.trans d.middle.symm) (a.inside.trans d.inside.symm)
  have hv := SimpleGraph.edgeSet_injective (bits_inj a.paired d.paired hr)
  have eq : a.q.order.forest = d.q.order.forest := congrArg (fun π => Plan.tree π H.coe) hp
  have s := a.sound.assign
  rw [eq] at s
  have u := roots_unique s d.sound.assign hz
  exact congrArg₂ Branch.mk (congrArg₃ Order.mk hp hv u) he

instance finite : Finite (Ticket r g H) := Finite.of_injective data data_inj
instance fintype : Fintype (Ticket r g H) := Fintype.ofFinite _
end Ticket

end
end CoulombR3.Section3.FirstEquality
