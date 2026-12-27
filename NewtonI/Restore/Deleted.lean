import NewtonI.Restore.Chord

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

def under (bg : Background) (p : PinLedger.Plan H) (N Y : ℝ) :=
  2*Y*N^(-100*pinLevels bg (p.i+1))

structure Duo (P Q : Trial A) (bg : Background) (p : PinLedger.Plan H) (l : List (Move H.verts))
    (u : PairId A.n → ℝ) (d D Y : ℝ) : Prop where
  rows : Inputs P Q d D
  left : Playback P bg p l
  right : Playback Q bg p l
  est : Estimates P Q bg p u
  agree : SameAngles P Q bg p (remaining p)
  pin : Away P Q p u
  held : Held P Q H.verts Y
  rule : ∀ j < Pins.Powers.count (Gcut bg), pinB bg p.i j ≤ d
  rate : AtRate bg p l d
  room : under bg p P.N Y ≤ D

namespace Duo
variable (g : Duo P Q bg p l u d D Y)
include g
lemma discarded (e : H.Adj x y') (m : s(x,y') ∈ p.L) :
    Small P Q x.val y'.val D := by
  have r := (g.left.ledger (u:=u) (t₀:=fun _ => 0)).1
  have r' := (g.right.ledger (u:=u) (t₀:=fun _ => 0)).1
  by_cases n : s(x,y') ∈ covered l
  case neg =>
    have h₁ := g.left.full (e:=s(x,y')) g.rate m n
    have h₂ := g.right.full (e:=s(x,y')) g.rate m n
    have key : embedEdge H s(x,y') = s(x.val,y'.val) := rfl
    rw [key,P.event_pair e.ne] at h₁
    rw [key,Q.event_pair e.ne] at h₂
    exact g.rows.moderate e.ne h₁ h₂
  obtain ⟨j,hj,k,_,gm,B,i,i'⟩ := Restoration.read_book r r' n
  have jt : j < Pins.Powers.count (Gcut bg) := hj.trans_le
    (g.left.short.trans (step_budget g.left.valid))
  have en := e.ne
  have light (a : ℝ) (ha : a ≤ d) (l₁ : P.eventW s(x.val,y'.val) ≤ P.N^a)
      (l₂ : Q.eventW s(x.val,y'.val) ≤ Q.N^a) :
      Small P Q x.val y'.val D := by
    rw [P.event_pair en] at l₁
    rw [Q.event_pair en] at l₂
    exact g.rows.moderate en (l₁.trans (Real.rpow_le_rpow_of_exponent_le P.one ha))
      (l₂.trans (Real.rpow_le_rpow_of_exponent_le Q.one ha))
  obtain ⟨f,a,b⟩ := pin_stage bg g.left.valid.1 jt
  cases k with
  | weak e₀ =>
    have eq : s(x,y') = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    exact light (-pinA bg p.i j) (by linarith [g.rule j jt,pinLevels_pos bg (p.i+1)]) i i'
  | ordinary e₀ r₀ =>
    have eq : s(x,y') = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    exact light _ (g.rule j jt) i.1 i'.1
  | group W =>
    obtain ⟨C,c,k,f'⟩ := i _ gm
    obtain ⟨C',c',_,f''⟩ := i' _ gm
    have ac := g.left.valid.2.2.2.2.2.2.2.1
    have wf := g.left.valid.2.2.2.2.2.2.2.2.2.2.2.1
    have eq : C = C' := circuit_unique ac c.mem c.loop
      (fun _ hf ne => wf (f' (Finset.mem_erase.mpr ⟨ne,hf⟩))) c'.mem c'.loop
      (fun _ hf ne => wf (f'' (Finset.mem_erase.mpr ⟨ne,hf⟩)))
    subst C'
    obtain ⟨np,cost⟩ := g.est.chord j jt C _ c c' k f'
    have h := chord (u:=u) e c.loop c.mem
      (fun i j ij => g.pin i j (wf (f' ij)) (np _ ij)) g.held cost
    have hy := (ends en H.verts x.property y'.property g.held).nn
    intro t ht
    exact (h _ ht).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le P.one
        (show -3*pinA bg p.i j/2 ≤ -100*pinLevels bg (p.i+1) by
          linarith [pinLevels_pos bg (p.i+1)])) (by positivity)).trans g.room)
end Duo

end
end NewtonI.Restore


