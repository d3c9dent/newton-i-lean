import CoulombR3.Section3.SeedScale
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

variable {F : Book r sizes} {ι : Type} [Fintype ι]

def part (r : Coordinates.Range) (assign : ∀ H : Full n, Fin (sizes H) → Option ι)
    (u : Cases r n sizes → ℝ≥0∞) (o : ι) (H : Full n) :=
  ∑ a : Route r H, ∑ j : Fin (sizes H), if assign H j = some o then u ⟨⟨H,a⟩,j⟩ else 0

lemma total_part (assign : ∀ H : Full n, Fin (sizes H) → Option ι)
    (u : Cases r n sizes → ℝ≥0∞) :
    ∑ o, ∑ H, part r assign u o H ≤ ∑ t, u t := by
  rw [Finset.sum_comm,Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun H _ => ?_
  unfold part
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  cases assign H j <;> simp

theorem Grown.collect (w : Grown r B A b₀ η k (labels O.hn (O.hc z)) I₀ D)
    (h : Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)
    (assign : ∀ H : Full n, Fin (sizes H) → Option ι) (o : ι)
    (s : ∀ H : Full n, D ≤ H → ∃ idx, assign H idx = some o ∧
      F.Covers B U bM d ε D₀ Z A b₀ k b O.hn (O.hc z) D H idx b₂)
    (u : Cases r n sizes → ℝ≥0∞)
    (pay : ∀ j, (F j).Pays O U bM d ε b₀ η k b z.val (u j)) :
    min b₂ 1 ≤ ∑ H, part r assign u o H := by
  let Y := Pins.underlying (select r B A ε D₀ Z (labels O.hn (O.hc z)) D)
  have t : ∀ H ∈ Y, ∃ t : Pins.Request n,
      Pins.Valid B U r.base A (labels O.hn (O.hc z)) H r.g k b r.ν t ∧
      contribution r B A ε O.hn (O.hc z) D H
        (Pins.eligible B U r.base A d bM (labels O.hn (O.hc z)) H
          (by exact_mod_cast O.hn) Z r.g k b r.ν t) b₂ ≤ part r assign u o H := by
    intro H p
    obtain ⟨idx,l,q⟩ := s H (pool p).1
    obtain ⟨a,t,m,e⟩ := w.retain h p q
    refine ⟨t,e.2.2.1.2.2,?_⟩
    have v := pay ⟨⟨H,a⟩,idx⟩ z rfl t b₂ e
    change contribution _ _ _ _ _ _ (a.J.map H.hom) _ _ _ ≤ _ at v
    rw [m] at v
    unfold part
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ idx))
    rw [ite_eq_left l]
    exact v
  choose f hf using t
  let T := fun H => if m : H ∈ Y then f H m else (⟨0,∅,fun _ => univ,∅⟩ : Pins.Request n)
  have t' (H) (p : H ∈ Y) : T H = f H p := dite_eq_left p
  have g := (w.pick h.select (O.good z)).2.2 k b T (fun H p => (t' H p).symm ▸ (hf H p).1)
  let X := fun H => Pins.eligible B U r.base A d bM (labels O.hn (O.hc z)) H
    (by exact_mod_cast O.hn) Z r.g k b r.ν (T H)
  refine (w.scaled (h.lower h.tables.ap (O.good z) w) X b₂ g.2).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ Y))
  refine Finset.sum_le_sum fun H p => ?_
  unfold X; rw [t' H p]
  exact (hf H p).2

end
end CoulombR3.Section3.Specification
