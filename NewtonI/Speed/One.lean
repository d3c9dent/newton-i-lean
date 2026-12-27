import NewtonI.Speed.Grid

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}

def sent (M : Menu A bg h₀ k) (P : Trial A) (y : Sample A.n) (J : Full A.n) :=
  ∀ (H : Full A.n) (t : Pass bg h₀ H), Agrees P t → subgraph t = J → t.cut = none →
    ∃ j, ∀ U, Covers P t (M H t j) y U 1

lemma normal_pass (g : Seed.Grown P bg I J) (s : Stop.Usable P ch C₀ C)
    (c : Tuned bg ch Mp C₀ A.n) (m : Physical.Matches bg A A.n)
    (x : J.verts) (d₀ : H ∈ Seed.retained P ch J) :
    ∃ t : Pass bg h₀ H, Agrees P t ∧ subgraph t = J ∧ t.cut = none ∧ t.ξ.val.val = x.val := by
  obtain ⟨book,_,f⟩ := g.ordinary s c m x
  obtain ⟨q,p,_⟩ := f H d₀
  obtain ⟨t,a,_,e,h,r⟩ := g.pass s c d₀ p (by intros e v;contradiction)
  have y : t.q.order.π.middle = none := by rw [e,p.mid];rfl
  refine ⟨t,a,h,?_,r⟩
  rw [t.middle] at y
  exact Option.map_eq_none_iff.mp y

lemma explained (g : Seed.Grown P bg I J) (s : Stop.Usable P ch C₀ C)
    (c : Tuned bg ch Mp C₀ A.n) (m : Physical.Matches bg A A.n)
    (h : sent menu P y J) : Explained menu P ch Mp y := by
  refine ⟨Unit,inferInstance,fun _ _ _ => some (),fun _ => 1,by simp,?_⟩
  rintro _ _
  refine ⟨I,J,g,?_⟩
  intro H m₁
  obtain ⟨x,hx⟩ := g.connected.nonempty
  obtain ⟨t,a,e,r,_⟩ := normal_pass g s c m ⟨x,hx⟩ m₁
  obtain ⟨j,k⟩ := h H t a e r
  exact ⟨t,emptyList _ _,j,a,e,none_soft r,fun _ m => (Finset.notMem_empty _ m).elim,rfl,k _⟩

abbrev Marker (bg : Background) := Fin (seedLimit bg+1)

def vertex (t : Pass bg h₀ H) (j : Marker bg) : t.J.verts :=
  if h : j.val < Fintype.card t.J.verts then (Fintype.equivFin _).symm ⟨j,h⟩ else t.entry

lemma find_vertex (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg) (u : t.J.verts) :
    ∃ j, vertex t j = u := by
  let j := Fintype.equivFin _ u
  refine ⟨⟨j.val,j.isLt.trans_le (Route.inside_size size)⟩,?_⟩
  rw [vertex,dif_pos j.isLt]
  exact (Fintype.equivFin _).symm_apply_apply _

abbrev Indices (bg : Background) := Fin (bins bg) × Marker bg × Marker bg
def amount (bg : Background) := Fintype.card (Indices bg)

def board (b : Stop.Known X (qChoice bg err h₀) σ) (ρ h : ℝ) : Menu A bg h₀ (amount bg) :=
  fun _ t j =>
    let i := (Fintype.equivFin (Indices bg)).symm j
    ask b t (vertex t i.2.1) (vertex t i.2.2) (exponent bg i.1) ρ h

lemma board_select (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg) (i : Fin (bins bg))
    (d : Gate t u v (exponent bg i) ρ (X y))
    (k : coreInv (X y) t ≤ (X y).N ^ purchase bg (exponent bg i) h) :
    ∃ j, ∀ U, Covers (X y) t (board b₀ ρ h H t j) y U 1 := by
  obtain ⟨x,rfl⟩ := find_vertex size u
  obtain ⟨z,rfl⟩ := find_vertex size v
  refine ⟨Fintype.equivFin (Indices bg) (i,x,z),fun _ => ?_⟩
  simp only [board,Equiv.symm_apply_apply]
  exact flat_covers _ d k


end
end NewtonI.Speed
