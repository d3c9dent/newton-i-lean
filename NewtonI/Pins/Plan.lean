import NewtonI.Pins.Ledger
import CoulombR3.Section3.CoordinatesList
import CoulombR3.Section2.ReduceIndexed

/-! Gap, matching, rooted forest and small union of sync paths chosen
before drawing the times. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest

namespace PinLedger
variable {A : Cover.Family} {H : (Complete A.n).Subgraph} {R : Trial A}
  {bg : Background}

/-- Data that can be compared across two histories with the same underlying graph. -/
structure Plan {n : ℕ} (H : (Complete n).Subgraph) where
  i : ℕ
  M : SimpleGraph H.verts
  L : List (Sym2 H.verts)
  z : H.verts → H.verts
  paths : Finset (Sym2 H.verts)

abbrev Plan.U {n : ℕ} {H : (Complete n).Subgraph} (p : Plan H) :=
  H.coe.deleteEdges {e | e ∈ p.L}

def Plan.Valid (p : Plan H) (bg : Background) (R : Trial A) : Prop :=
  p.i ≤ (Gcut bg) ∧ Gap H R.pinQ R.N (pinLevels bg) p.i ∧
    p.M = pinPairs R H (pinLevels bg (p.i + 1)) ∧ Matching p.M ∧ p.L.Nodup ∧
    p.L.length < 2 * (Gcut bg) ∧ p.M ≤ p.U ∧ p.U.IsAcyclic ∧
    (restoreBridges H.coe p.L).IsTree ∧ Assignment p.U p.z ∧
    p.paths.card ≤ p.L.length * (pinLimits bg).k ∧ (↑p.paths : Set _) ⊆ p.U.edgeSet ∧
    (∀ e ∈ p.L, e ∈ H.coe.edgeSet ∧ e ∉ p.M.edgeSet) ∧
    (H.coe.IsTree → p.L = [])

/-- Unrooted trace. The sampling argument only uses structural validity.
Rooted reductions provide a different, two-stage trace. -/
def Plan.Unrooted (p : Plan H) (bg : Background) (R : Trial A) : Prop :=
    ∃ S Q W F j, j ≤ p.L.length ∧
      Pruned left right none (Finset.univ : Finset (Live H.coe p.M)) S Q ∧
      BoundTrace H.coe p.M none (R.eventW ∘ embedEdge H)
        (fun t => R.N ^ (-pinA bg p.i t)) (fun t => R.N ^ pinB bg p.i t)
        (fun v => p.z (pick v))
        (Covers H.coe p.M p.U (R.eventQ ∘ embedEdge H) (R.eventW ∘ embedEdge H)
          R.N (pinA bg p.i) (pinLimits bg).k p.paths) 0 S p.L j W F ∧
      ∀ v e, (v,e) ∈ Q++W → e.val ∈ p.U.edgeSet ∧
        ∃ x y, s(x,y) = e.val ∧ p.M.connectedComponentMk y = v ∧
          (p.U.deleteEdges {e.val}).Reachable (p.z y) x

lemma slot_count {j : ℕ} (h : j < 2 * (Gcut bg)) : j < Powers.count (Gcut bg) := by
  unfold Powers.count
  omega

section
attribute [local instance high] Coordinates.Replay.liveEq
variable {V : Type} [Fintype V] {J M : SimpleGraph V}
  {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {z : M.ConnectedComponent → V}
  {i j : ℕ} {S K : Finset (Live J M)} {L : List (Sym2 V)}
  {pay : ℕ → Finset (Live J M) → Finset (Live J M) → Prop}
  {W : List (M.ConnectedComponent × Live J M)}

lemma empty_core (sub : M ≤ J) (ac : J.IsAcyclic)
    (c : Core left right none S) : S = ∅ := by
  have h : liftGraph S ≤ J := (lift_mono (Finset.subset_univ S)).trans_eq (original sub)
  by_contra t
  obtain ⟨e,f⟩ := batch_nonempty (Finset.ne_empty_iff_nonempty.mp t) c (ac.anti h)
  exact (Finset.mem_sdiff.mp f).2 (Finset.mem_sdiff.mp f).1

lemma empty_run (sub : M ≤ J) (ac : J.IsAcyclic)
    {U : List (Live J M)} (h : RootRun J M none w a b z i S U W K) :
    U = [] ∧ K = ∅ := by
  cases h with
  | done c _ => exact ⟨rfl,empty_core sub ac c⟩
  | next c f _ _ _ =>
    have n := empty_core sub ac c
    have m := f.elim And.left (fun t => t.2.1.1)
    rw [n] at m
    contradiction

lemma empty_trace (sub : M ≤ J) (ac : J.IsAcyclic)
    (h : BoundTrace J M none w a b z pay i S L j W K) : L = [] := by
  cases h with
  | stop h => rw [(empty_run sub ac h).1]; rfl
  | batch h c e _ _ _ _ _ _ _ =>
    obtain ⟨f,m,_⟩ := e
    have n := c.1 m
    rw [(empty_run sub ac h).2] at n
    contradiction
end

theorem build_plan {err : ℝ} (herr : 0 < err) (hs : R.Stopped)
    (hq : R.q = qChoice bg err herr) (safe : R.pinCycles bg)
    (tree : R.smallTrees (pinLimits bg).k (dTree bg err))
    (X : Chart A) (hr : stampedRank (R.marked (nu bg)) X.1 < (Gcut bg)) :
    ∃ p : Plan X.1.sub, p.Valid bg R ∧ p.Unrooted bg R := by
  obtain ⟨i,hi,gap⟩ := pin_gap R bg X hr
  have hl : R.L.lam = lam bg := by rw [Trial.L, hq]; rfl
  have sc (j : ℕ) (hj : j < 2*(Gcut bg)) :
      0 < pinA bg i j ∧ pinA bg i j < alpha bg ∧ (pinLimits bg).low ≤ pinB bg i j ∧
      0 < pinB bg i j ∧ pinB bg i j < R.L.lam / 10 ∧
      Sync.size (Gcut bg) (pinB bg i j) ≤ (pinLimits bg).k := by
    rw [hl]
    obtain ⟨a,b,c,d,e,f,_⟩ := (pinLimits bg).tests i hi j (slot_count hj)
    exact ⟨a,b,c,d,e,f⟩
  let M := pinPairs R X.1.sub (pinLevels bg (i+1))
  have sub : M ≤ X.1.sub.coe := pinPairs_le _ _ _
  obtain ⟨rk,profile,mt,⟨L,nd,len,mu,ac,rt,z,assign,hseal⟩,_⟩ :=
    proposition_reduce_profile R hs X (R.marked (nu bg)) hr M sub
      (pinPairs_fuse R bg herr hq X.1.sub i) (dTree_pos bg herr)
      (dTree_lt_tenth bg herr) (alpha_pos bg) (pinA bg i) (pinB bg i) sc
      (fun J hc ha hn => tree J hc ha hn) (fun j hj => by simpa [Trial.cycleSafe] using safe i hi j (slot_count hj))
  obtain ⟨S,Q,W,F,j,hj,pr,tr,en⟩ := hseal
  rw [Nat.zero_add] at hj
  have u := (root_log sub none pr (forgetTrace tr)).1
  obtain ⟨E,ec,eu,et⟩ := record sub mt R.G.N_one (dTree_pos bg herr)
    (dTree_lt_tenth bg herr) rk profile (fun j hj => (sc j hj).2.2.2.2.2)
    (hj.trans_lt len) u tr
  exact ⟨⟨i,M,L,z,E⟩,⟨hi,gap,rfl,mt,nd,len,mu,ac,rt,assign,ec,eu,
    Coordinates.Replay.trace_mem et,fun t => empty_trace sub t.isAcyclic et⟩,
    S,Q,W,F,j,hj,pr,et,en⟩

end PinLedger
end
end NewtonI.Physical


