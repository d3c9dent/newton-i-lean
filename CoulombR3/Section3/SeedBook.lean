import CoulombR3.Section3.SeedReady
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

variable {sizes : Full n → ℕ} {z : O.S} {C : ℝ}

abbrev Book (r : Coordinates.Range) (sizes : Full n → ℕ) :=
  (j : Cases r n sizes) → Test j.1.2

def Book.Costs (F : Book r sizes) (B : ExtendedBackground) (U : Pins.Calibration) (A θ : ℝ) :=
  ∀ j, (F j).Costs B U A θ

def Test.Captures (w : Test a) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d Z A : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (b₂ : ℝ≥0∞) :=
  ∃ t : Pins.Request n, a.Legal B U A k b hn hc t ∧
    w.seat.Transfer B U bM d Z A k (b+1) hn hc
      (a.useTimes B U A d bM Z k b hn hc t) b₂ w.majorant

def Book.Covers (F : Book r sizes) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d ε D₀ Z A b₀ : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (D H : Full n) (idx : Fin (sizes H)) (b₂ : ℝ≥0∞) :=
  H ∈ Pins.underlying (select r B A ε D₀ Z (labels hn hc) D) →
    ∃ (ξ : (D.comap H.hom).verts) (cut : Option (Sym2 (D.comap H.hom).verts)),
    Allowed r B A hn hc cut ∧ ∀ a : Route r H, a.mode = .specified (D.comap H.hom) ξ cut →
      a.Compatible B U A ε D₀ Z b₀ k hn hc →
      (F ⟨⟨H,a⟩,idx⟩).Captures B U bM d Z A k b hn hc b₂

variable {F : Book r sizes} {idx : Fin (sizes H)}

theorem Grown.retain (w : Grown r B A b₀ η k (labels O.hn (O.hc z)) I₀ D)
    (h : Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)
    (p : H ∈ Pins.underlying (select r B A ε D₀ Z (labels O.hn (O.hc z)) D))
    (s : F.Covers B U bM d ε D₀ Z A b₀ k b O.hn (O.hc z) D H idx b₂) :
    ∃ (a : Route r H) (t : Pins.Request n), a.J.map H.hom = D ∧
      (F ⟨⟨H,a⟩,idx⟩).Handles O U bM d ε b₀ η k b z t b₂ := by
  obtain ⟨graphs,slot,_⟩ := w.pick h.select (O.good z)
  obtain ⟨i,li,gap⟩ := slot H p
  obtain ⟨ξ,cut,allow,covers⟩ := s p
  obtain ⟨sub,lt,_⟩ := pool p
  have pr := O.good z
  have v : Request r B A ε D₀ Z b₀ k i O.hn (O.hc z) (.specified (D.comap H.hom) ξ cut) :=
    ⟨pr.pref,pr.clean,graphs H p,li,gap,w.permit (track h.tables.ap pr) h.small p allow⟩
  have l := h.setup.win.lane _ pr.pref 0 (Nat.zero_le _)
  rw [r.initial] at l
  obtain ⟨a,m,c⟩ := choose_route h.requests v l.some lt allow
  obtain ⟨t,ok⟩ := covers a m c
  have eq : a.J.map H.hom = D := by rw [(Mode.specified.inj m).1,within sub]
  refine ⟨a,t,eq,⟨?_,?_,c.1.gap,c.2⟩,?_,ok⟩
  · rw [eq]; exact p
  · rw [eq]; exact w.terminal h.small
  rw [eq]; exact w.heavy

end
end CoulombR3.Section3.Specification
