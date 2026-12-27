import CoulombR3.Section3.SeedTheorem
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

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g
lemma at_slot (slot : i ≤ r.g) (np : 1 ≤ P.N)
    (l : j < r.J) :
    P.N^(-r.lo i j) ≤ P.N^coarse r H m₀ ∧ P.N^(r.hi i j) ≤ P.N^coarse r H m₀ := by
  obtain ⟨_,_,_,t⟩ := Pins.Powers.tests r.g r.ha r.p
  obtain ⟨a,_,_,_,b,_⟩ := t i slot j l
  change 0 < r.lo i j at a
  change r.hi i j < r.p.lam/10 at b
  have h := (coarse_bounds r H m₀).1
  exact ⟨Real.rpow_le_rpow_of_exponent_le np (by linarith [FirstEquality.top_pos r]),
    Real.rpow_le_rpow_of_exponent_le np ((largest ..).trans h)⟩

theorem precise_high (slot : i ≤ r.g) (np : 1 ≤ P.N)
    (permit : Permit r B A b₀ k hn hc m₀) (s : Result r B A k i hn hc m₀ q) :
    High H.coe q.tree (cost B A H hn hc) (P.N^coarse r H m₀) := by
  intro x l u v h b no
  have out : s(u,v) ∈ q.order.π.omitted := by
    by_contra z
    exact no (s.sub.1 (deleteEdges_adj.mpr ⟨h,z⟩))
  have mem : s(u,v) ∈ covered q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · have z : Given H m₀ = some s(u,v) := by rw [← s.choice]; simpa using a
      rw [coarse,z,ite_eq_right (by simp)] at l
      cases m₀ with
      | plain => contradiction
      | specified J ξ cut =>
        change SeedInfo r B A b₀ k hn hc J cut at permit
        obtain ⟨f,hf,m⟩ := Option.map_eq_some_iff.mp z
        have y := (permit.ask f hf).2
        rw [m] at y
        exact (y.not_gt (l.trans b)).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := group_of_high book mem (l.trans b)
    (fun j h => at_slot slot np (h.trans_le s.gen.sound.drop.len))
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  have d : q.tree.Adj i j := edgeSet_mono s.sub.1 (p _ m ne)
  exact (show (above q.tree (cost B A H hn hc) x).Adj i j from
    ⟨d,b.trans_le (t.least _ m ne)⟩).reachable

lemma Route.Compatible.threshold (u : a.Compatible B U A ε D₀ Z b₀ k hn hc) (ap : 0 < A) :
    FirstEquality.High a.J.coe (FirstEquality.part a.J a.q.tree)
      ((Section3.total B A (labels hn hc) ∘ embedEdge H) ∘ embedEdge a.J)
      ((n:ℝ)^coarse r H a.mode) := by
  have np : 1 ≤ P.N := by
    rw [(physical u.1.phys.first).size]
    exact_mod_cast (by omega : 1 ≤ n)
  have h := precise_high u.1.slot np u.1.permit u.2.1
  rw [(physical u.1.phys.first).size] at h
  rw [weight_id ap u.1]
  exact h.part a.tree a.held.connect

end
end CoulombR3.Section3.Specification
