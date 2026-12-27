import CoulombR3.Section3.PlainSlow
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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
def Visible (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) (H : Full n) :=
  ∀ e ∈ cyclic H.coe, e ∈ (present H B A P).edgeSet

lemma visible_cycle (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (X : Pins.Graphs n) (p : 4 / (r.K:ℝ) < alpha0)
    (h : ∀ e ∈ cyclicEdgesOutside ⊥ X,
      (n:ℝ)^(-4/(r.K:ℝ)) ≤ total B A (labels hn hc) e) :
    Visible B A P X.1.sub := by
  intro e m
  have a := transfer_present X (⊥ : X.1.sub.coe.Subgraph) (w:=total B A (labels hn hc))
    (t:=(n:ℝ)^(-4/(r.K:ℝ))) (fun j q => h j ⟨q.1,by simp,q.2.2⟩) e m (by simp)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have ne : u.val ≠ v.val := fun t => (show X.1.sub.coe.Adj u v from (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1).ne (Subtype.ext t)
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact ⟨ne,(Real.rpow_le_rpow_of_exponent_le one
      (show -alpha0 ≤ -4/(r.K:ℝ) by rw [neg_div]; linarith)).trans
      (a.trans_eq (price_eq hn hc B A ne))⟩

lemma chord_loop {u v : H.verts} (s : q.tree ≤ H.coe) (tree : q.tree.IsTree)
    (m : H.coe.Adj u v) (no : ¬ q.tree.Adj u v) :
    s(u,v) ∈ cyclic H.coe ∧ ∀ e ∈ (treePath q.tree tree u v).edges, e ∈ cyclic H.coe := by
  let p := treePath q.tree tree u v
  have e : s(v,u) ∉ p.edges := fun l => no (show q.tree.Adj v u from p.edges_subset_edgeSet l).symm
  have c : (Walk.cons m.symm (p.mapLe s)).IsCycle :=
    (Walk.cons_isCycle_iff ..).mpr ⟨(treePath_isPath _ _ _ _).mapLe s,
      by rw [Walk.edges_mapLe_eq_edges]; exact e⟩
  have g : ∀ e ∈ (Walk.cons m.symm (p.mapLe s)).edges, e ∈ cyclic H.coe :=
    fun _ t => by
      have a := (Walk.cons m.symm (p.mapLe s)).edges_subset_edgeSet t
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr a,
        fun b => (isBridge_iff_forall_cycle_notMem a).mp b _ c t⟩
  rw [Walk.edges_cons,Walk.edges_mapLe_eq_edges] at g
  exact ⟨g _ (List.mem_cons.mpr (.inl Sym2.eq_swap)),fun _ t => g _ (List.mem_cons.mpr (.inr t))⟩

lemma Visible.chord (h : Visible B A P H) (s : q.tree ≤ H.coe) (tree : q.tree.IsTree)
    {e : Sym2 H.verts} (m : e ∈ H.coe.edgeSet) (no : e ∉ q.tree.edgeSet) :
    IsPresentChord q.tree tree (present H B A P) e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have b : H.coe.Adj u v := m
    obtain ⟨a,g⟩ := chord_loop s tree b no
    refine ⟨u,v,rfl,b.ne,no,h _ a,?_⟩
    have l := walk_support_isChain (present H B A P) ((treePath q.tree tree u v).transfer _
      (fun e m => h _ (g e m)))
    rwa [Walk.support_transfer] at l
end
end CoulombR3.Section3.FirstEquality
