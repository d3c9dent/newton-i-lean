import NewtonI.Coordinates.Charge
import CoulombR3.Section3.CoordinatesLock

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
open Replay
open CoulombR3.Section3.Coordinates.Tree
attribute [local instance high] Replay.liveEq
variable {l : List (Move H.verts)} {i j : ℕ} {t₀ : H.verts → ℝ}

def pinRates (P : Trial A) (bg : Background) (p : PinLedger.Plan H) : Rates H.verts where
  mass := SyncPin.W P H
  lo i := P.N ^ (-pinA bg p.i i)
  hi i := P.N ^ pinB bg p.i i
  chord i e := ∃ C, SyncPin.Chord P H C e (pinA bg p.i i) ∧ C.card ≤ (pinLimits bg).k ∧
    C.erase e ⊆ p.paths

lemma pays_recorded (P : Trial A) (bg : Background) (p : PinLedger.Plan H) (j : ℕ) :
    Replay.Pays (D:=H.coe) (R:=p.M) none id (pinRates P bg p) (SyncPin.W P H) (Cut p bg P) j := by
  intro i hi B T _ _ ready _ _ ch cut e he
  rw [across_id]
  exact ⟨_,recorded cut ready ch e he⟩

def blank (p : PinLedger.Plan H) := gauge p.U p.M p.z (fun _ => 0) (fun _ => 0)

structure Script (P : Trial A) (bg : Background) (p : PinLedger.Plan H)
    (l : List (Move H.verts)) : Prop where
  valid : p.Valid bg P
  manual : Manual (blank p) p.M (pinRates P bg p) ∅ 0 l l.length
  covered : Replay.covered l = p.L.toFinset
  short : l.length ≤ p.L.length

lemma script_exists (h : p.Valid bg P ∧ p.Unrooted bg P) : ∃ l, Script P bg p l := by
  have orig := h.1
  obtain ⟨⟨_,_,_,mt,nd,_,sub,ac,_,ass,_⟩,S,Q,W,K,j,le,pre,tr,en⟩ := h
  have b : Basis (blank p) p.U p.M p.z (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub mt _ _
  have law := row_id (A:=p.L) (D:=H.coe) (M:=p.M) b.toDirected
  have rd : ReadLog (blank p) id (Q++W) := by
    intro v e a
    obtain ⟨u,x,y,k,m,o⟩ := en v e a
    rw [← k] at u o
    exact ⟨x,y,k,m,law.read x y u o⟩
  have a := (Replay.Flow.start law.parent).prune pre (rd.split.1.log b.rooted.ord)
  obtain ⟨l,ok,m,_⟩ := trace_manual (chart_id p.M) b.rooted (q:=pinRates P bg p)
    (μ:=SyncPin.W P H) (pay:=Cut p bg P) (fun e => by rw [across_id]; rfl)
    tr (pays_recorded P bg p j) a rd.split.2 law.skip nd (Z:=∅) (by simp)
    (fun e he => by simp at he)
  have len : j = l.length := by simpa using ok.length
  rw [lift_id] at m
  subst j
  exact ⟨l,orig,ok,m,le⟩

def roots (p : PinLedger.Plan H) (l : List (Move H.verts)) (u : PairId A.n → ℝ)
    (t₀ : H.verts → ℝ) := setRoot (blank p) p.M l u t₀

def gaugeAt (p : PinLedger.Plan H) (l : List (Move H.verts)) (u : PairId A.n → ℝ)
    (t₀ : H.verts → ℝ) := gauge p.U p.M p.z u (roots p l u t₀)

variable (h : Script P bg p l)
include h

lemma Script.basis : Basis (gaugeAt p l u t₀) p.U p.M p.z u (roots p l u t₀) := by
  obtain ⟨_,_,_,mt,_,_,sub,ac,_,ass,_⟩ := h.valid
  exact Tree.basis ac ass sub mt _ _

lemma Script.ledger :
    Book (gaugeAt p l u t₀) p.M (pinRates P bg p) ∅ 0 l l.length ∧
      Anchored (gaugeAt p l u t₀) l :=
  ⟨h.manual.book rfl h.basis.rooted,h.manual.agree rfl h.basis⟩

end
end NewtonI.Coordinates


