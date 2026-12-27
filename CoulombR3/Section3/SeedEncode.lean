import CoulombR3.Section3.SeedSize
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

open Counting
abbrev Routes (r : Coordinates.Range) (n : ℕ) := Σ H : Full n, Route r H

abbrev Details (r : Coordinates.Range) (s : Set (Fin n)) :=
  Start.Listing s r.g × Fin (Route.overhead r ^ Fintype.card s)

abbrev Entries (r : Coordinates.Range) (n : ℕ) :=
  Σ s : Set (Fin n), Trees s × Details r s

namespace Route
lemma listing (a : Route r H) :
    ∃ l : Start.Listing H.verts r.g,
      Start.recover (V:=Fin n) ⟨_,⟨a.q.tree,a.tree⟩,l⟩ = H.edgeSet := by
  have c := a.small
  unfold rank at c
  have u := a.small
  have h (j) (m : j ∈ omitted a.q) :
      ∃ e : Sym2 H.verts, Sym2.map Subtype.val e = j := by
    have e : j ∈ H.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp m).1
    rw [← H.image_coe_edgeSet_coe] at e
    obtain ⟨v,_,t⟩ := e
    exact ⟨v,t⟩
  obtain ⟨l,hl⟩ := Start.list_exists H.verts _ (by omega : (omitted a.q).card ≤ r.g) h
  refine ⟨l,?_⟩
  change (Sym2.map Subtype.val '' a.q.tree.edgeSet) ∪ Start.listed l = H.edgeSet
  have t : (Sym2.map Subtype.val '' a.q.tree.edgeSet) = ↑(retained H a.q.tree) := by
    ext j
    simp only [retained,Finset.mem_coe,Finset.mem_image,SimpleGraph.mem_edgeFinset]
    rfl
  rw [t,hl,omitted,← Finset.coe_union,Finset.union_sdiff_of_subset (retained_sub a.span)]
  simp [Reduction.edges]

def idCode (r : Coordinates.Range) (H : Full n) :
    Route r H ↪ Fin (overhead r ^ Fintype.card H.verts) :=
  (Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact count r H)).some
end Route

def encode (t : Routes r n) : Entries r n :=
  ⟨_,⟨t.2.q.tree,t.2.tree⟩,t.2.listing.choose,Route.idCode r t.1 t.2⟩

def recover (e : Entries r n) := Start.recover (V:=Fin n) ⟨e.1,e.2.1,e.2.2.1⟩

theorem encode_inj : Injective (encode (r:=r) (n:=n)) := by
  rintro ⟨H,a⟩ ⟨J,b⟩ h
  have v : H.verts = J.verts := congrArg Sigma.fst h
  have e : H.edgeSet = J.edgeSet :=
    a.listing.choose_spec.symm.trans ((congrArg recover h).trans b.listing.choose_spec)
  have t : H = J := by
    refine Subgraph.ext v ?_
    funext i j
    exact propext (show s(i,j) ∈ H.edgeSet ↔ s(i,j) ∈ J.edgeSet by rw [e])
  subst J
  have u := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk H) ((Route.idCode r H).injective
    (congrArg (fun p => p.2.2) u))

def choices (r : Coordinates.Range) := 5^r.g * Route.overhead r

lemma details_bound (r : Coordinates.Range) (s : Set (Fin n)) (p : 0 < Fintype.card s) :
    Fintype.card (Details r s) ≤ choices r ^ Fintype.card s := by
  unfold Details
  rw [Fintype.card_prod,Fintype.card_fin,choices,mul_pow]
  exact Nat.mul_le_mul (((Size.edges _).opt p).vec _) le_rfl

end
end CoulombR3.Section3.Specification
