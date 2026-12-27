import NewtonI.Coordinates.Order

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

/-- A replay may leave one additional cyclic edge for the last perturbation.
Both histories must satisfy the small unweighted kernel mass criterion.
A prescribed cut is never a restored bridge. -/
structure Playback (P : Trial A) (bg : Background) (p : PinLedger.Plan H)
    (l : List (Move H.verts)) : Prop where
  valid : p.Valid bg P
  manual : Manual (blank p) p.M (pinRates P bg p) ∅ 0 l l.length
  short : l.length ≤ p.L.length
  sub : covered l ⊆ p.L.toFinset
  missing : ∀ e ∈ p.L, e ∉ covered l →
    p.L.toFinset = insert e (covered l) ∧
    e ∉ (restoreBridges H.coe p.L).edgeSet ∧
    P.eventW (embedEdge H e) ≤ P.N^(2*lam bg) ∧
    P.G.star (P.label (embedEdge H e)) ≤ P.N^(-(pinParam bg p.i).a/2)

lemma Script.play (h : Script P bg p l) : Playback P bg p l :=
  ⟨h.valid,h.manual,h.short,h.covered.subset,fun e m n =>
    (n (by rw [h.covered,List.mem_toFinset];exact m)).elim⟩

/-- Exponent used in the bridge restoration estimate. -/
def AtRate (bg : Background) (p : PinLedger.Plan H) (l : List (Move H.verts)) (d : ℝ) :=
  covered l = p.L.toFinset ∨ 2 * lam bg ≤ d

lemma Playback.full (a : Playback P bg p l) {d : ℝ} (rate : AtRate bg p l d)
    {e : Sym2 H.verts} (m : e ∈ p.L) (n : e ∉ covered l) :
    P.eventW (embedEdge H e) ≤ P.N^d := by
  rcases rate with h|h
  · exact (n (by rw [h,List.mem_toFinset];exact m)).elim
  exact (a.missing e m n).2.2.1.trans (Real.rpow_le_rpow_of_exponent_le P.one h)

variable (h : Playback P bg p l)
include h

lemma Playback.basis : Basis (gaugeAt p l u t₀) p.U p.M p.z u (roots p l u t₀) := by
  obtain ⟨_,_,_,mt,_,_,sub,ac,_,ass,_⟩ := h.valid
  exact Tree.basis ac ass sub mt _ _

lemma Playback.ledger :
    Book (gaugeAt p l u t₀) p.M (pinRates P bg p) ∅ 0 l l.length ∧
      Anchored (gaugeAt p l u t₀) l :=
  ⟨h.manual.book rfl h.basis.rooted,h.manual.agree rfl h.basis⟩

end
end NewtonI.Coordinates



