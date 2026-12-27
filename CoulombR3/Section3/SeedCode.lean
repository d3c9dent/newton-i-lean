import CoulombR3.Section3.SeedChoose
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

namespace Route
abbrev Code (r : Coordinates.Range) (H : Full n) :=
  Ticket.Code r H × Set H.verts × Set H.coe.edgeSet × Option (Sym2 H.verts) ×
    (Fin r.J → Option (ActionCode H))

def data (a : Route r H) : Code r H :=
  ((⟨a.i,Nat.lt_succ_of_le a.slot⟩,a.ξ.val,restrictBits _ a.F,restrictBits _ a.S,
    restrictBits _ a.q.order.R.edgeSet,{x | a.q.order.z x = x},
    serial a.q.deleted _ id,serial a.q.order.π.outside _ (actionCode H)),
      a.J.verts,restrictBits H.coe.edgeSet a.J.edgeSet,a.q.order.π.middle,
      serial a.q.order.π.inside _ (actionCode H))

lemma length (a : Route r H) : a.q.deleted.length ≤ 2*r.g := by
  have t := a.sound.drop.size
  rw [a.eq,List.toFinset_card_of_nodup a.nd] at t
  exact_mod_cast t

lemma outside (a : Route r H) : a.q.order.π.outside.length ≤ r.J :=
  (Nat.le_add_right ..).trans a.sound.drop.len

lemma inward (a : Route r H) : a.q.order.π.inside.length ≤ r.J :=
  (Nat.le_add_left ..).trans a.sound.drop.len

lemma paired (a : Route r H) : a.q.order.R.edgeSet ⊆ H.coe.edgeSet :=
  edgeSet_mono (a.sound.sub.trans (a.sub.trans a.span))

lemma extensional {a d : Route r H} (q : a.q = d.q) (i : a.i = d.i)
    (x : a.ξ.val = d.ξ.val) (F : a.F = d.F) (S : a.S = d.S) (j : a.J = d.J) : a = d := by
  have t := (a.middle.symm.trans (congrArg (fun q : Branch H => q.order.π.middle) q)).trans d.middle
  cases a; cases d
  simp only at q i x F S j t
  subst_vars
  have h := Subtype.ext x
  have g := Option.map_injective (embed_inj _) t
  subst_vars; rfl

theorem data_inj : Injective (data (r:=r) (H:=H)) := by
  intro a d v
  simp only [data,Prod.mk.injEq,Fin.mk.injEq] at v
  obtain ⟨⟨hi,hx,hf,hs,hr,hz,hd,hm⟩,hj,hb,mid,ins⟩ := v
  have h : a.J = d.J := by
    have eq := bits_inj a.J.edgeSet_subset d.J.edgeSet_subset hb
    refine Subgraph.ext hj ?_
    funext i j
    exact propext (show s(i,j) ∈ a.J.edgeSet ↔ s(i,j) ∈ d.J.edgeSet by rw [eq])
  apply extensional _ hi hx (bits_inj a.dist d.dist hf) (bits_inj a.main d.main hs) h
  have he := serial_inj a.length d.length (fun _ _ _ _ e => e) hd
  have hw := serial_inj a.outside d.outside (action_inj
    (a.q.order.π.left.trans a.sound.drop.sub)
    (d.q.order.π.left.trans d.sound.drop.sub)) hm
  have iu := serial_inj a.inward d.inward (action_inj
    (a.q.order.π.right.trans a.sound.drop.sub)
    (d.q.order.π.right.trans d.sound.drop.sub)) ins
  have hp : a.q.order.π = d.q.order.π :=
    congrArg₃ Plan.mk hw mid iu
  have hv := SimpleGraph.edgeSet_injective (bits_inj a.paired d.paired hr)
  have eq : a.q.order.forest = d.q.order.forest := congrArg (fun π => Plan.tree π H.coe) hp
  have s := a.sound.assign
  rw [eq] at s
  have u := roots_unique s d.sound.assign hz
  exact congrArg₂ Branch.mk (congrArg₃ Order.mk hp hv u) he

set_option synthInstance.maxSize 3000
instance codeFinite : Finite (Code r H) := by unfold Code; infer_instance
instance finite : Finite (Route r H) := Finite.of_injective data data_inj
instance fintype : Fintype (Route r H) := Fintype.ofFinite _
end Route

end
end CoulombR3.Section3.Specification
