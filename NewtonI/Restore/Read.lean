import NewtonI.Restore.Chain
import CoulombR3.Section3.RestoreShear

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (castPin undo)
variable {L : Layout H.verts} {z' : H.verts}

def observed (P : Trial A) (L : Layout H.verts) (i : H.verts) :=
  castPin (L.clock i) (L.row i (P.P.z (L.anchor i)))

lemma read_eq {b : CoulombR3.Section2.Particles.State A.n} {v : Phases H.verts} (a : P.P.x = fill b v)
    (fit : L.Fits P.P.s) (i : H.verts) :
    NewtonI.Coordinates.measure L b v i = observed P L i := by
  rw [NewtonI.Coordinates.measure,slide_val,NewtonI.Coordinates.unsheared,← a,
    P.P.regular.evolve_eq P.P.size (show L.anchor i ∈ P.P.J from ⟨le_max_right _ _,fit i⟩)]
  rfl

def ReadSame (P Q : Trial A) (L : Layout H.verts) (x : H.verts) :=
  ∀ i, i = x ∨ L.parent i ≠ none → observed P L i = observed Q L i

lemma read_root (g : ReadSame (H:=H) P Q L x) (m : L.parent x = none) :
    phase P Q x (L.anchor x) = 0 := by
  have b := undo _ (g x (.inl rfl))
  rw [L.root m,L.root m] at b
  have l : X P Q x (L.anchor x) = 0 := sub_eq_zero.mpr (congrArg Prod.fst b)
  have r : V P Q x (L.anchor x) = 0 := sub_eq_zero.mpr (congrArg Prod.snd b)
  change ‖X P Q x _‖ + ‖V P Q x _‖ = 0
  simp [l,r]

lemma read_link (g : ReadSame (H:=H) P Q L x) (m : L.parent y' = some z') :
    rel P Q y' z' (L.anchor y') = 0 := by
  have b := undo _ (g y' (.inr (by simp [m])))
  rw [L.child m,L.child m] at b
  have e : P.P.z (L.anchor y') y'-Q.P.z (L.anchor y') y' =
      P.P.z (L.anchor y') z'-Q.P.z (L.anchor y') z' := by
    linear_combination (norm:=abel) b
  have l : X P Q y' (L.anchor y') = X P Q z' (L.anchor y') := congrArg Prod.fst e
  have r : V P Q y' (L.anchor y') = V P Q z' (L.anchor y') := congrArg Prod.snd e
  simp [rel,l,r]

def atEdge (p : PinLedger.Plan H) (u : PairId A.n → ℝ) (L : Layout H.verts) (x y : H.verts) :=
  if p.M.Adj x y then L.anchor x else clock H u s(x,y)
lemma fixed (g : ReadSame (H:=H) P Q L x) (b : Tree.Basis L p.U p.M p.z u t₀)
    (i j : H.verts) (ij : p.U.Adj i j) :
    rel P Q i j (atEdge p u L i j) = 0 := by
  rcases b.join ij with a|a
  · have e : atEdge p u L i j = L.anchor i := by
      unfold atEdge
      split
      · rfl
      rename_i n
      rw [Layout.anchor,b.other a n,Sym2.eq_swap]; rfl
    rw [e]; exact read_link g a
  have e : atEdge p u L i j = L.anchor j := by
    unfold atEdge
    split
    · rename_i n; exact b.same n
    rename_i n
    rw [Layout.anchor,b.other a (fun g => n g.symm)]; rfl
  rw [e,sw]
  exact read_link g a

end
end NewtonI.Restore
