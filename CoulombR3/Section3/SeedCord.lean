import CoulombR3.Section3.SeedRestore
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

def Lit (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) (J : H.coe.Subgraph) :=
  ∀ e ∈ cyclic H.coe, e ∉ J.edgeSet → e ∈ (present H B A P).edgeSet

lemma lit_graph (X : Pins.Graphs n) (J : X.val.sub.coe.Subgraph) {cut : Option (Sym2 J.verts)}
    (l : Stop.Track B A P) (a : 4*r.α ≤ alpha0)
    (s₁ : r.SeedInfo B A b₀ k hn hc J cut) :
    Lit B A P J := by
  have v := transfer_present X J (w:=Section3.total B A (labels hn hc)) (t:=(n:ℝ)^(-(4*r.α)))
    (fun e m => by
      have h := s₁.present _ m.1 m.2.1 m.2.2
      rw [l.size,l.bill] at h;exact h)
  intro e m b
  have f := v e m b
  induction e using Sym2.inductionOn with
  | _ u z =>
    have ne : u.val ≠ z.val := fun t => (show X.1.sub.coe.Adj u z from
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1).ne (Subtype.ext t)
    exact ⟨ne,(Real.rpow_le_rpow_of_exponent_le l.old
      (neg_le_neg a)).trans (f.trans_eq (price_eq hn hc B A ne))⟩

lemma light (ap : 0 < A) (a : 4*r.α ≤ alpha0)
    (u : Request r B A ε D₀ Z b₀ k i hn hc (.specified J ξ cut)) : Lit B A P J := by
  obtain ⟨_,X,ex,_⟩ := u.chosen
  have z := u.phys.first
  obtain ⟨_,_,_,_,t,⟨_,v,_,e,_⟩,_⟩ := z
  have l : Stop.Track B A P := ⟨physical u.phys.first,hn,e.le.trans v,ap⟩
  subst H
  exact lit_graph X J l a (cut:=cut) (b₀:=b₀) (k:=k) (hn:=hn) (hc:=hc) u.permit

def ExteriorCheck (J : H.coe.Subgraph) (B : ExtendedBackground) (A d : ℝ)
    (P : GroupSystem n) (q : Branch H) (v : TreeVolume.Times q) :=
  ∀ j : Ed q, j.val ∉ J.edgeSet → PointCheck B A d P v j

lemma outer_one (tree : q.tree.IsTree) (held : Held tree J) (span : q.tree ≤ H.coe)
    (l : Lit B A P J) (o : Orientation q) (check : ExteriorCheck J B A d P q v)
    (z : 0 < (extra q J).card) : HasOutside J B A d P o v := by
  obtain ⟨e,a,b⟩ := delta_chord z
  obtain ⟨m,no⟩ := mem_chords.mp a
  induction e using Sym2.inductionOn with
  | _ u y =>
    have m : H.coe.Adj u y := m
    have no : ¬q.tree.Adj u y := no
    obtain ⟨c,k⟩ := chord_loop span tree m no
    refine ⟨tree,u,y,⟨m,no,(l _ c b).2,?_⟩,b⟩
    intro lt j path
    have g : j.val ∉ J.edgeSet := by
      intro h
      have p := treePath_isPath q.tree tree u y
      let : DecidableEq H.verts := fun a b => Classical.propDecidable (a=b)
      have v := held.long _ _ m.symm (fun t => no t.symm)
        (fun a => b (Sym2.eq_swap ▸ a)) _ p ⟨_,path,h⟩
      apply lt.not_ge
      apply (v.trans (Finset.card_le_card Finset.sdiff_subset)).trans
      exact (List.toFinset_card_le _).trans_eq (by rw [Walk.length_edges,treePath_length])
    have seen := l _ (k _ path) g
    rw [o.names] at seen
    exact ⟨seen.2, check j g⟩

end
end CoulombR3.Section3.Specification
