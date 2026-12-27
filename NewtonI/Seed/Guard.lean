import NewtonI.Seed.Bid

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

/-- The terminal condition of the enlargement depends on three tests per edge. -/
def Halt (P : Trial A) (bg : Background) (J : Full A.n) :=
  ∀ K, ¬ Reduction.Move P.N (seedEta bg) (alpha bg) (seedB bg) P.eventW (Gcut bg) (seedK bg) J K

def Guard (P : Trial A) (t : Pass bg h₀ H) :=
  Coarse.SeedTree t.q t.J ∧ Halt P bg (subgraph t) ∧
    (subgraph t).Connected ∧ (subgraph t).edgeSet.ncard ≤ seedLimit bg

lemma guard_of (g : Grown P bg I (subgraph t)) (a : Agrees P t) : Guard P t := by
  obtain ⟨_,Y,_,_,_,eq,_⟩ := a.1.inside
  exact ⟨⟨a.1.long,Y,eq⟩,g.ended.2.1,g.connected,g.size⟩

lemma Guard.grown (h : Guard P t) : Coarse.Grown P t.J := by
  refine ⟨subgraph t,seedEta bg,alpha bg,seedB bg,Gcut bg,seedK bg,alpha_pos bg,(seed_small bg).1,
    Relation.ReflTransGen.refl,h.2.1,le_rfl,h.2.2.1,h.2.2.2,?_⟩
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (alpha_pos bg).le)

def check (P : Trial A) (bg : Background) : PairId A.n ⊕ PairId A.n ⊕ PairId A.n → Prop :=
  Sum.elim (fun e => P.N^seedEta bg < P.eventW e)
    (Sum.elim (fun e => P.N^(-(4*alpha bg)) ≤ P.eventW e)
      (fun e => P.eventW e < P.N^seedB bg))

lemma Halt.change (h : Halt P bg J) (u : ∀ i, check P bg i ↔ check Q bg i) : Halt Q bg J := by
  intro K a
  apply h K
  rcases a with ⟨x,m,y,b,z,k,e⟩|⟨d₁,d₂,d₃,d₄,d₅,d₆⟩
  · exact .inl ⟨x,m,y,b,z,(u (.inl _)).mpr k,e⟩
  refine .inr ⟨d₁,d₂,d₃,d₄,fun i m => (u (.inr (.inl i))).mpr (d₅ i m),?_⟩
  refine Nat.le_trans (Nat.le_of_eq (congrArg Finset.card ?_)) d₆
  exact Finset.filter_congr fun i _ => u (.inr (.inr i))

lemma guardB (z : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) :
    Known fun y => Guard (X y) t := by
  apply Known.bits (fun y => check (X y) bg)
  · rintro (e|e|e)
    · exact Known.lt (measurable_const (a:=(A.n:ℝ)^seedEta bg)) (z.labelW e)
    · exact Known.le (measurable_const (a:=(A.n:ℝ)^(-(4*alpha bg)))) (z.labelW e)
    exact Known.lt (z.labelW e) (measurable_const (a:=(A.n:ℝ)^seedB bg))
  intro x y h g
  exact ⟨g.1,g.2.1.change h,g.2.2⟩

end
end NewtonI.Seed

