import NewtonI.Seed.Account
import NewtonI.Seed.Guard
import NewtonI.Plain.Picture
import CoulombR3.Section3.SeedFibre

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t} {u : Pins.Times A.n}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}

open Specification (focus Core focus_meas)
abbrev Inside (t : Pass bg h₀ H) := TreeVolume.Config (Core t.q t.J)

def dial (tm : Timer t) (x : Ed t.q → RoughPin) :=
  (layout tm (observedTimes x)).anchor t.origin

structure Picture (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ)
    (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) (tm : Timer t)
    (z : TreeVolume.Config (Ed t.q)) (direct : Set (Ed t.q) := ∅) : Prop where
  guard : Guard P t
  us : Stop.Usable P ch C₀ C
  reg : Window P ch Mp t d (observedTimes z.1)
  gate : (P.P.x,observedTimes z.1) ∈ r.gate
  seen : Coarse.Sampled P ch Mp C₀ (decode t) t.q.order.moves t.turn t.origin direct a (rate bg t.cut) z.1 z.2
    (dial tm z.1) (tm.atRoot (observedTimes z.1))
  fan : Fan.Bound P.w (fanM bg)

def Major (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ)
    (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) (tm : Timer t)
    (F : Inside t → ℝ≥0∞) :=
  ∀ P z, Picture P ch Mp C₀ C a t d r tm z →
    r.value (P.P.x,observedTimes z.1) ≤ F (focus t.J z)

/-- Revealing a true pin at its own anchor removes the discounted law
only at that edge. In particular the external tags are unchanged. -/
def tagsFor (t : Pass bg h₀ H) (direct : Set (Ed t.q)) :=
  {i : Ed t.q | discounted t.F t.q direct i}

lemma tagsFor_sub (t : Pass bg h₀ H) (direct : Set (Ed t.q)) : tagsFor t direct ⊆ tags t :=
  fun i h => ⟨h.1,h.2.1,notMem_empty i⟩

lemma tag_fit (a : Playback P bg (decode t) t.q.order.moves) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) (direct : Set (Ed t.q)) :
    ValidTag t.q P direct (tagsFor t direct) := by
  have v := tag_valid a b m
  refine ⟨fun i h n => ?_,fun i u => v.2 i (tagsFor_sub t _ u)⟩
  have s := v.1 i h (notMem_empty _)
  exact ⟨s.1,s.2.1,n⟩

abbrev fees (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) (t : Pass bg h₀ H)
    (direct : Set (Ed t.q) := ∅) :=
  defaultPrices Q ch a (rate bg t.cut) t.q (tagsFor t direct)

def debit (A : Cover.Family) {H : Full A.n} (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (C₀ a : ℝ) (t : Pass bg h₀ H) (m : ℝ≥0∞) :=
  ENNReal.ofReal (rent t) * (ENNReal.ofReal (treePrice bg h₀ C₀ t.q) * (densityLoss A H bg Mp ch.B *
      (expense t.q (office A bg ch a (rate bg t.cut)) * m)))

variable (w : Population X E ch Mp C₀ C a)
include w

theorem picture_at (direct : Set (Ed t.q))
    (fit : ∀ v, anchorsFit t.turn direct v (layout tm v)) (cal : Calibrated ch Mp C₀ a A.n)
    (stop : ∀ y v, y ∈ E → (y,v) ∈ r.gate → Guard (X y) t)
    {F : Inside t → ℝ≥0∞} (mf : Measurable F) (bd : ∀ P z, X P.P.x = P → Picture P ch Mp C₀ C a t d r tm z direct →
      r.value (P.P.x,observedTimes z.1) ≤ F (focus t.J z)) :
    spend X E ch Mp t d r ≤ 0 ∨
    ∃ (Q : Trial A) (v : TreeVolume.Times t.q) (Z : Set (TreeVolume.Config (Ed t.q))),
      Window Q ch Mp t d v ∧ Stop.Usable Q ch C₀ C ∧
      Coarse.PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q direct (tagsFor t direct) a ∧
      MeasurableSet Z ∧ (∀ z ∈ Z, ∃ P, X P.P.x = P ∧ Picture P ch Mp C₀ C a t d r tm z direct) ∧
      spend X E ch Mp t d r ≤ debit A ch Mp C₀ a t
        (integrate (Tree.laws (fees Q ch a t direct)) (Z.indicator (F ∘ focus t.J))) := by
  obtain ⟨T,Z,mt,sub,mz,ae,pay₁,pay₂⟩ := core w t d r tm direct
  have h := account w ae
  rcases T.eq_empty_or_nonempty with e|⟨⟨y₀,v₀⟩,hv₀⟩
  · left
    apply h.trans
    simp [e,Tree.pay]
  obtain ⟨hy,reg₀,_⟩ := sub hv₀
  have u := w.prior y₀ hy
  have aux (z : TreeVolume.Config (Ed t.q)) (y : Sample A.n) (v : TreeVolume.Times t.q)
      (m : (y,v) ∈ region X E ch Mp t d r)
      (eq : FirstEquality.code t.q (rad H (rate bg t.cut)) (photo X tm direct (y,v)) =
        FirstEquality.code t.q (rad H (rate bg t.cut)) z) :
      Picture (X y) ch Mp C₀ C a t d r tm z direct := by
    obtain ⟨ey,reg,gate⟩ := m
    have e : v = observedTimes z.1 := congrArg Prod.fst eq
    subst v
    have k := w.prior y ey
    exact ⟨stop y _ ey gate,k,reg,by rw [w.init _ ey]; exact gate,⟨reg.ready tm k w.tuned,reg.centered,w.back _ ey,
      (reg.identity (s:=rad H (rate bg t.cut)) tm k w.tuned direct
        (y:=observedData z.1 z.2)).mp eq.symm,rfl⟩,w.fan _ ey⟩
  right
  refine ⟨X y₀,v₀,Z,reg₀,u,⟨⟨v₀,_,reg₀.ready tm u w.tuned⟩,w.back _ hy,
    tag_fit reg₀.script u.toPrefixOK reg₀.dist direct⟩,mz,?_,h.trans ?_⟩
  · intro z hz
    obtain ⟨⟨y,v⟩,m,eq⟩ := pay₂ z hz
    exact ⟨X y,congrArg X (w.init y m.1),aux z y v m eq⟩
  have live : AdmissibleTree ch Mp C₀ (Stop.armPower ch.c) C (decode t) t.q.order.moves (book t d)
      t.turn t.origin direct (tagsFor t direct) tm.atRoot a (rate bg t.cut) T r.value (Z.indicator (F ∘ focus t.J))
      (fun y => treeSignal (X y) t.q) := by
    intro y v hv
    obtain ⟨ey,reg,_⟩ := sub hv
    have k := w.prior y ey
    refine ⟨X y,w.init _ ey,reg.observed tm k w.tuned (w.back _ ey) direct (fit _) ?_,
      tag_fit reg.script k.toPrefixOK reg.dist direct,rfl⟩
    intro z hz
    have eq := (reg.identity tm k w.tuned direct).mpr hz
    rw [indicator_of_mem (pay₁ (y,v) hv _ eq)]
    have j := bd _ _ (congrArg X (w.init y ey)) (aux (pack v z) y v (sub hv) eq.symm)
    rw [w.init _ ey] at j
    exact j
  have cost := ordinary_volume (scheme t) cal.toEquipped w.matched cal.cut cal.speed
    mt r.valueB ((mf.comp focus_meas).indicator mz) reg₀.stamp live
  exact mul_le_mul_right cost _

theorem picture (cal : Calibrated ch Mp C₀ a A.n)
    (stop : ∀ y v, y ∈ E → (y,v) ∈ r.gate → Guard (X y) t)
    {F : Inside t → ℝ≥0∞} (mf : Measurable F) (bd : Major ch Mp C₀ C a t d r tm F) :
    spend X E ch Mp t d r ≤ 0 ∨
    ∃ (Q : Trial A) (v : TreeVolume.Times t.q) (Z : Set (TreeVolume.Config (Ed t.q))),
      Window Q ch Mp t d v ∧ Stop.Usable Q ch C₀ C ∧
      Coarse.PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q ∅ (tags t) a ∧
      MeasurableSet Z ∧ (∀ z ∈ Z, ∃ P, X P.P.x = P ∧ Picture P ch Mp C₀ C a t d r tm z) ∧
      spend X E ch Mp t d r ≤ debit A ch Mp C₀ a t
        (integrate (Tree.laws (fees Q ch a t)) (Z.indicator (F ∘ focus t.J))) :=
  picture_at w ∅ (fun _ _ h => False.elim h) cal stop mf (fun P z _ => bd P z)

end
end NewtonI.Seed




