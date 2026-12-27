import NewtonI.Spread.Excise
import NewtonI.Seed.Admit
import NewtonI.Seed.Cycle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ : PairId A.n}
  {t₁ : Pass bg h₀ H} {a₁ b₁ : ℝ}

lemma booked_time (pr : P.Prescribed Mp)
    (h : t₀ ∈ timesOf P bg C (decode t₁) pr)
    (m : e₀ ∈ H.edgeSet) (v : e₀ ∈ pr.edges) : t₀ e₀ ∈ pr.set e₀ := by
  have w := (h.1 e₀ m).1
  simp only [goodQ,ite_eq_left v] at w
  split_ifs at w <;> first | exact w | exact w.1 | exact w.1.1

lemma Windows.meets (w : Windows P S₀) {J : Full A.n}
    (sz : J.edgeSet.ncard ≤ Mp) (sub : J ≤ H) (p : e₀ ∈ J.edgeSet)
    (h : t₀ ∈ timesOf P bg C (decode t₁) (w.book J sz)) :
    t₀ e₀ ∈ w.target e₀ :=
  booked_time (w.book J sz) h (Subgraph.edgeSet_mono sub p) (by
    change e₀ ∈ Reduction.edges J
    simpa [Reduction.edges] using p)

lemma Windows.finds (w : Windows P S₀) (cy : Seed.Cycle P bg I₀ S₀ k a₁ b₁)
    (gr : Seed.Grown P bg I₀ J₀) (e : subgraph t₁ = J₀)
    (sz : J₀.edgeSet.ncard ≤ Mp) (sub : J₀ ≤ H)
    (h : t₀ ∈ timesOf P bg C (decode t₁) (w.book J₀ sz)) :
    Found P t₁ (P.N^(2*a₁)) (trials (Tree.scaleRange bg h₀)) t₀ := by
  have s : (↑S₀ : Set _) ⊆ J₀.edgeSet := cy.subset.trans (Subgraph.edgeSet_mono gr.ended.2.2.1)
  have incl : (↑S₀ : Set _) ⊆ (t₁.J.map H.hom).edgeSet := by change _ ⊆ (subgraph t₁).edgeSet; rwa [e]
  have x := w.meets sz sub (s w.left) h
  have y := w.meets sz sub (s w.right) h
  rw [w.outer_eq] at x
  rw [w.inner_eq] at y
  rcases le_total (0:ℝ) (t₀ w.inner - t₀ w.outer) with m|m
  · exact actual_gap cy.cycle incl cy.ne cy.span w.left w.right
      ((w.gap _ x _ y).trans_eq (abs_of_nonneg m))
  exact actual_gap cy.cycle incl cy.ne cy.span w.right w.left
    ((w.gap _ x _ y).trans_eq (by rw [abs_of_nonpos m,neg_sub]))

theorem cycle_clocks (gr : Seed.Grown P bg I₀ J₀) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (m : H ∈ Seed.retained P ch J₀)
    (y : J₀.verts) (cy : Seed.Cycle P bg I₀ S₀ k a₁ b₁)
    (w : Windows P S₀) (sz : seedLimit bg ≤ Mp) :
    ∃ (t : Pass bg h₀ H) (pr : P.Prescribed Mp), Agrees P t ∧ subgraph t = J₀ ∧
      t.ξ.val.val = y.val ∧ removed t = selectCut P w.outer ∧ Soft P t ∧
      P.CompatibleIQ pr ((decode t).iq P) ∧
      (∀ v ∈ timesOf P bg ch.B (decode t) pr,
        Found P t (P.N^(2*a₁)) (trials (Tree.scaleRange bg h₀)) v) := by
  obtain ⟨t,g,e,r,l,j,v⟩ := excise gr s tune m y cy.cycle
    (cy.subset.trans (Subgraph.edgeSet_mono gr.ended.2.2.1)) w.left
  have b := gr.size.trans sz
  exact ⟨t,w.book J₀ b,g,e,r,l,j,w.compatible b v,fun _ h =>
    w.finds cy gr e b (retained_le m).1 h⟩

end
end NewtonI.Spread

