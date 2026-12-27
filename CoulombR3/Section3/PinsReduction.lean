import CoulombR3.Section2.ReducePaper
import CoulombR3.Section3.PinsLists
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


open Reduction Reduction.Blocks
variable {m g k : ℕ} {B : ExtendedBackground} {p : LocalTestParams}
  {A ε C d δ α b₀ : ℝ}

def pairs (H : Full n) (f : Sym2 (Fin n) → LocalEdge P) (y : ℝ) :=
  H.coe.deleteEdges {e | P.N^(-(1/3:ℝ)+y) < (f (embedEdge H e)).initialScale}

lemma pairs_iff (H : Full n) (f : Sym2 (Fin n) → LocalEdge P) (y : ℝ) (v w : H.verts) :
    (pairs H f y).Adj v w ↔ H.Adj v w ∧ (f s(v.val,w.val)).initialScale ≤ P.N^(-(1/3:ℝ)+y) := by
  change (s(v,w) ∈ (pairs H f y).edgeSet) ↔ _
  rw [pairs,edgeSet_deleteEdges,Set.mem_sdiff]
  change (H.Adj v w ∧ ¬ P.N^(-(1/3:ℝ)+y) < (f s(v.val,w.val)).initialScale) ↔ _
  rw [not_lt]

def Reduced (B : ExtendedBackground) (p : LocalTestParams) (A α b₀ : ℝ) (g k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (H : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (y : ℝ) (γ β : ℕ → ℝ) : Prop :=
    let M := pairs H.1.sub (labels hn hc) y
    let w := fun e => weight B A (labels hn hc e)
    let W := w ∘ embedEdge H.1.sub
    let Q := (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => P.N^(-γ i)
    let b := fun i => P.N^(β i)
    Matching M ∧
    (∃ L : List (Sym2 H.1.sub.verts), L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q P.N a b γ 0 L z) ∧
    ∀ (I : Full n) (J : G.Subgraph) (η : ℝ), η < 1/100 →
      Ended P.N η α b₀ w g k I (J.map H.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, P.N^(-(4*α)) ≤ w e) →
      ∀ (o : J.verts) (r : Option (Sym2 J.verts)),
      (∀ e, r = some e → e ∈ cyclic J.coe ∧ W (embedEdge J e) ≤ P.N^(2*p.lam)) →
      SeedResult G J o M W a b γ Q P.N g r

theorem reduce_gap
    {u : Calibration} {p₀ : LocalTestParams} {M d₂ : ℝ}
    (t : Timetable P B u p₀ A d₂ M) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (X : PhysicalLocalConclusion P B p A u.ε C d)
    (H : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    {ν : ℕ → ℝ} (slots : Slots g ν d₂) (rk : stampedRank (actualF (labels hn hc) ν) H.1 < g)
    {i : ℕ} (hi : i ≤ g)
    (gap : Gap H.1.sub (fun j => (labels hn hc j).initialScale) P.N ν i)
    (same : p.nu = ν i)
    (hd : 0 < δ) (hs : δ < 1/10) (hp : 0 < α)
    (γ β : ℕ → ℝ) (sc : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
      0 < β i ∧ β i < p.lam/10 ∧ size g (β i) ≤ k)
    (tree : ∀ J : Full n, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ edges J, weight B A (labels hn hc e) ≤ P.N^(1+δ))
    (safe : ∀ i, i < 2*g → ¬ Test (· < ·) ⊤
      (qtime B A (labels hn hc))
      (fun e => weight B A (labels hn hc e))
      (size g (β i)) (P.N^(-γ i)) (P.N^(β i)) (P.N^(-(2*γ i)))) :
    Reduced B p A α b₀ g k hn hc H (ν (i+1)) γ β ∧
    ∀ x y : H.1.sub.verts, H.1.sub.Adj x y →
      ¬ (pairs H.1.sub (labels hn hc) (ν (i+1))).Adj x y →
      P.N^(-(1/3:ℝ)+p.nu) ≤ (labels hn hc s(x.val,y.val)).initialScale := by
  have n1 : 1 < P.N := by linarith [t.large]
  constructor
  · refine proposition_2_11_reduce hn hc n1 X H _ rk
      (pairs H.1.sub (labels hn hc) (ν (i+1))) (deleteEdges_le _) ?_ hd hs hp γ β sc tree safe
    intro x y a
    rw [same]
    exact ((pairs_iff ..).mp a).2.trans (slots.mono n1.le (Nat.le_succ i) (by omega))
  intro x y a na
  rw [same]
  exact (gap _ (show s(x.val,y.val) ∈ H.1.sub.edgeSet from a)).resolve_left
    (fun h => na ((pairs_iff ..).mpr ⟨a,h⟩))


end
end CoulombR3.Section3.Pins
