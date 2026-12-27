import CoulombR3.Section3.SeedRestrict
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

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

variable (cp : 1 ≤ C)
include cp in
lemma core_pin (w : Coordinates.Range) (B : ExtendedBackground)
    (tree : (twig q J).IsTree) (x : J.verts) (σ : SimpleGraph J.verts)
    (l y : J.verts) (e : roughChild (twig q J) tree x σ l y)
    (z : RoughPin) (m : z ∈ proper w B C tree x σ y) :
    z.1 ∈ Icc (-roughDelta n) B.T ∧ Kick.speed n z ≤ 1 ∧
      ‖z.2.1‖+‖z.2.2‖+mass n B.Tbar B.T z ≤ budget w B C*Kick.speed n z := by
  have f := m.2.2 ⟨l,e⟩
  exact ⟨f.2.1,speed_le ..,f.2.2.1.trans
    (mul_le_mul_of_nonneg_right (budget_le w B cp).2.2 (qs ..))⟩

include cp in
lemma core_kick (w : Coordinates.Range) (B : ExtendedBackground)
    (tree : (twig q J).IsTree) (x : J.verts) (σ : SimpleGraph J.verts)
    (l y : J.verts) (e : roughChild (twig q J) tree x σ l y)
    (z : RoughPin) (m : z ∈ proper w B C tree x σ y)
    (hz : z.1 ∈ Icc (roughDelta n) (B.T-roughDelta n)) (s : ℝ) (hs : s = step n ∨ s = -step n) :
    tail n B.Tbar B.T (step n) z ≤ budget w B C * step n ∧
    Kick.speed n z / budget w B C ≤ ‖roughKick (force n B.T) s z‖ := by
  have f := (m.2.2 ⟨l,e⟩).2.2.2 hz
  have b := (budget_le w B cp).2.2
  refine ⟨f.1.trans (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg (by positivity) _)),
    (div_le_div_of_nonneg_left (qs ..) (zero_lt_one.trans_le cp) b).trans ?_⟩
  rcases hs with rfl|rfl
  · exact f.2.1
  exact f.2.2


lemma all_long (sub : (twig q J).IsTree) (x y : J.verts) :
    (8 ≤ (treePath _ sub x y).edges.countP (roughExteriorEdge (fun _ => True))) ↔
      8 ≤ (twig q J).dist x y := by
  have v : ∀ e ∈ (treePath _ sub x y).edges, roughExteriorEdge (fun _ => True) e = true := by
    intro e h
    unfold roughExteriorEdge
    refine @decide_eq_true _ (Classical.propDecidable _) ?_
    induction e using Sym2.ind with | _ l r => exact ⟨l,by simp,trivial⟩
  rw [List.countP_eq_length.mpr v,Walk.length_edges,treePath_length]

lemma Diagram.at_m (j : Diagram q J x) (w : Coordinates.Range) (B : ExtendedBackground)
    (C : ℝ) (L : RoughSpatialField) (z : PhasePoint) : MeasurableSet (j.event w B C L z) :=
  (j.joint w B C L).preimage (measurable_id.prodMk measurable_const)

def localPrice (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (q : Branch H) (J : H.coe.Subgraph) :=
  roughEdgeCost (ceiling r B A) ^ (twig q J).edgeFinset.card *
    ENNReal.ofReal ((n:ℝ) ^ (-roughD0))

def Solo (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ)
    (L : RoughSpatialField) (n : ℕ) :=
  ∀ {H : Full n} {q : Branch H} {J : H.coe.Subgraph}
    (_tree : q.tree.IsTree) (sub : (twig q J).IsTree) (x : J.verts)
    (G : SimpleGraph J.verts) (a b : J.verts), qualified sub x G a b →
    ∀ μ, BranchLaw w B A x.val μ → ∀ z,
    Measure.pi (fun v : J.verts => μ v.val) ((direct sub x G a b).event w B C L z) ≤
      localPrice w B A q J

theorem solo_law (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (cp : 1 ≤ C) (data : RoughFieldData B.Tbar B.T) :
    ∀ᶠ n in atTop, Solo w B A C data.field n := by
  have cm : 1 ≤ ceiling w B A := le_max_left ..
  have ab : 1 ≤ constant w B A := le_max_left ..
  have h : 0 < budget w B C :=
    (zero_lt_one.trans_le cp).trans_le (budget_le w B cp).2.2
  have early := proposition_2_6_rough_edges.{0} cm data (extent_pos w B) h ab
    (by norm_num : (0:ℝ) ≤ 3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually early] with n h
  obtain ⟨one,_⟩ := h
  intro H q J tree sub x G a b p μ law z
  let := law.finite
  obtain ⟨m,pr,dom⟩ := law.density tree
  let := pr
  let ν := fun v : J.verts => μ v.val
  let m' := fun v : J.verts => m v.val
  let free := fun _ : J.verts => True
  let fixed := fun _ : {v // ¬ free v} => (0:RoughPin)
  let u := direct sub x G a b
  have dm : ∀ y, 0 < (twig q J).dist x y → ν y ≤
      ENNReal.ofReal (constant w B A * Real.log n ^ (3:ℝ)) •
      FreePin.ref B.Tbar B.T (extent w B) (m' y) := by
    intro y l
    rw [twig_dist tree sub] at l
    have v := dom _ l
    norm_num [TreeVolume.fee] at v ⊢
    exact v
  have inv : ∀ l y, roughChild (twig q J) sub x G l y →
      Invariant (roughInteriorLaw (roughDelta n) B.T (ν y)) := by
    rintro l y ⟨k,_⟩
    rw [twig_dist tree sub] at k
    exact (law.pins y.val (by intro e;rw [e,SimpleGraph.dist_self] at k;omega)).symm.interior _ _
  let long := 8 ≤ (treePath _ sub a b).edges.countP (roughExteriorEdge free)
  have test : long ∨ ((∀ y, roughPathPin _ sub x s(a,b) y → free y) ∧
      (chordCycleLen (twig q J) s(a,b) ≤ 300 → roughOneHard _ sub x G s(a,b))) := by
    by_cases l : long
    · exact .inl l
    exact .inr ⟨fun _ _ => trivial,fun _ => p.2.2.2 (lt_of_not_ge (mt (all_long sub a b).mpr l))⟩
  have k := one (twig q J) sub x a b p.1 p.2.1 free fixed (fun _ h => (h trivial).elim) G
    (fun e f => p.2.2.1 e f) (fun _ => force n B.T)
    (fun _ p => (force_int _ _ p).integrableOn) (fun _ => force_m _ _)
    z ν m' (fun i => law.mass _) dm (proper w B C sub x G) (proper_m w B C sub x G)
    (fun _ => Kick.speed n) (fun _ => speed_m n)
    (fun _ _ h => ⟨h.1,h.2.1⟩)
    (fun l y a g => inv l y a g) (core_pin cp w B sub x G)
    (core_kick cp w B sub x G) (fun _ _ _ g z _ _ => Kick.equiv g n B.T z) test
  have t := roughPi_apply_fixed ν free fixed (u.at_m w B C data.field z)
  have e : (fun v => if d : free v then ν v else Measure.dirac (fixed ⟨v,d⟩)) = ν :=
    funext fun _ => dite_eq_left trivial
  rw [e] at t
  refine t.le.trans (le_trans (measure_mono ?_) k.2)
  intro y h₁
  change _ ∈ u.event w B C data.field z at h₁
  have g := h₁.2 a b ⟨rfl,rfl⟩
  exact ⟨h₁.1,g.1,fun h _ => g.2 (lt_of_not_ge (mt (all_long sub a b).mpr h))⟩

end
end CoulombR3.Section3.Specification
