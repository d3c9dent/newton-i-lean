import CoulombR3.Section3.SpreadOnly
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (rk : graphNullity (a.J.map H.hom).coe ≤ 1)

lemma contained {f : LocalEdge P} (occ : Grown r B A b₀ η k (labels hn hc) I₀ D₁)
    (u : f.left ∈ D₁.verts ∨ f.right ∈ D₁.verts)
    (big : (n:ℝ)^η < Section3.total B A (labels hn hc) s(f.left,f.right)) :
    s(f.left,f.right) ∈ D₁.edgeSet := by
  rcases u with h|h
  · exact all_incident occ h f.property.1.ne big
  rw [Sym2.eq_swap] at big ⊢
  exact all_incident occ h f.property.1.ne.symm big

include vc occ rk in
lemma heavier (ap : 0 < A) (step : η < 1/100)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (m : e₀ ∈ S₀) (sel : removed a = some e₀)
    (w : Pins.weak B U r.base (labels hn hc e₀)) :
    ∃ f ∈ keptSet a, Section3.total B A (labels hn hc) e₀ <
      Section3.total B A (labels hn hc) f := by
  let e := labels hn hc e₀
  have eq : s(e.left,e.right) = e₀ :=
    labels_spec hn hc _ (not_isDiag_of_mem_edgeSet ⊤ (PinMoment.loop_in occ.cy m))
  have h : (a.J.map H.hom).Adj e.left e.right := by
    change s(e.left,e.right) ∈ (a.J.map H.hom).edgeSet
    rw [eq]
    exact occ.subset m
  obtain ⟨f,adj,big⟩ := pres e w.1
  have ne : s(f.left,f.right) ≠ e₀ := by
    intro g
    have l := labels_inverse hn hc f
    rw [g] at l
    exact adj.1 l
  have u : f.left ∈ (a.J.map H.hom).verts ∨ f.right ∈ (a.J.map H.hom).verts := by
    have x := (a.J.map H.hom).edge_vert h
    have y := (a.J.map H.hom).edge_vert h.symm
    rcases adj.2 with l|l|l|l
    · exact .inl (l ▸ x)
    · exact .inr (l ▸ x)
    · exact .inl (l ▸ y)
    · exact .inr (l ▸ y)
  have sz := (physical vc.1.phys.first).size
  have n1 : 1 ≤ P.N := by rw [sz]; exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨_,retained_of_ne rk (occ.subset m) (off_tree vc sel)
    (contained occ.grown u ?_) ne,?_⟩
  · rw [weight_id ap vc.1,weights,labels_inverse,← sz]
    exact (Real.rpow_le_rpow_of_exponent_le n1 (by linarith : η ≤ 3/10)).trans_lt big
  · rw [weight_id ap vc.1,weights,weights,labels_inverse]
    exact (lt_of_not_ge (fun g => w.1 (lic _ g))).trans_le
      ((Real.rpow_le_rpow_of_exponent_le n1 (by linarith [r.hu',r.hz] : 2*r.p.lam ≤ 3/10)).trans big.le)

end
end CoulombR3.Section3.Spread
