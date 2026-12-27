import NewtonI.Seed.Trace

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

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

def scripted (P : Trial A) (bg : Background) (V : H.coe.Subgraph)
    (X : List (Sym2 H.verts)) (Y : List (Sym2 V.verts)) (cut : Option (Sym2 V.verts))
    (j : ℕ) (p : PinLedger.Plan H) (π : CoulombR3.Section3.Coordinates.Plan H.verts) :=
  Replay.Script (blank p) p.M (pinRates P bg p) V X Y cut j π ∧
  DisjointGroups V p.U π.outside ∧ (∀ a ∈ V.verts, ∀ e, ¬Need (blank p) p.M π.outside a e) ∧
    ∀ a ∈ V.verts, ∀ e, lock (blank p) p.M (π.outside ++ π.inside) a = some e → e ∈ V.edgeSet

lemma ReadySeed.write (w : ReadySeed P bg err V x cut r M)
    (log : logged P bg r V M x K X₁ Y cut j ρ zi)
    (sz : (removals V X₁ Y).length ≤ 2*graphNullity H.coe)
    (sub : M ≤ leftOver V X₁ Y) (ac : (leftOver V X₁ Y).IsAcyclic)
    (tree : (restoreBridges H.coe (removals V X₁ Y)).IsTree)
    (ass : Assignment (leftOver V X₁ Y) ρ)
    (steps : j + Y.length < 2*Gcut bg)
    (stay : ∀ a b, (leftOver V X₁ Y).Reachable a b → b ∈ V.verts → ρ a ∈ V.verts)
    (small : graphNullity V.coe ≤ 1 → Y.length ≤ graphNullity V.coe) :
    ∃ (p : PinLedger.Plan H) (π : CoulombR3.Section3.Coordinates.Plan H.verts), p.Valid bg P ∧ p.L = removals V X₁ Y ∧
      scripted P bg V X₁ Y cut j p π ∧
      (∀ a b, (leftOver V X₁ Y).Reachable a b → b ∈ V.verts → p.z a ∈ V.verts) ∧
      (graphNullity V.coe = 0 → p.z x.val = x.val) := by
  by_cases zero : graphNullity V.coe = 0
  · have nil : Y = [] := List.length_eq_zero_iff.mp (by have := small (by omega);omega)
    have mid : cut = none := by
      cases cut with
      | none => rfl
      | some e =>
        obtain ⟨_,t,_⟩ := log.inner
        rw [nil] at t
        contradiction
    subst Y cut
    let z := shiftBase V ρ x
    obtain ⟨T,ec,eu,ex⟩ := export_paths P bg H r M (removals V X₁ []) z ac
    let p : PinLedger.Plan H := ⟨r,M,removals V X₁ [],z,T⟩
    have d := w.data p.L z T
    have asg := (center_root d.split.connected log.interior ass x).1
    have b : Basis (blank p) p.U M z (fun _ => 0) (fun _ => 0) :=
      basis ac asg sub d.main.mt _ _
    obtain ⟨π,u⟩ := center_write d log ass b.rooted b.toDirected ex (by simpa using steps)
    refine ⟨p,π,w.valid log sz sub ac tree asg ec eu,rfl,u,?_,?_⟩
    · intro a b h m
      change shiftBase V ρ x a ∈ _
      rw [shiftBase,ite_eq_left (stay _ _ h m)]
      exact x.2
    intro _
    change shiftBase V ρ x x.val = _
    rw [shiftBase,ite_eq_left (stay _ _ (.refl _) x.2)]
  obtain ⟨T,ec,eu,ex⟩ := export_paths P bg H r M (removals V X₁ Y) ρ ac
  let p : PinLedger.Plan H := ⟨r,M,removals V X₁ Y,ρ,T⟩
  have d := w.data p.L ρ T
  have b : Basis (blank p) p.U M ρ (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub d.main.mt _ _
  obtain ⟨π,u⟩ := write_locked d log b.rooted b.toDirected ex steps
  exact ⟨p,π,w.valid log sz sub ac tree ass ec eu,rfl,u,stay,fun h => (zero h).elim⟩

end
end NewtonI.Seed

