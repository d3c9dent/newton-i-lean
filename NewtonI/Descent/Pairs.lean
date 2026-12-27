import NewtonI.Outside.Deep

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Timing SimpleGraph
variable {n : ℕ} {S : Finset (Edge n)} {e f : Edge n} {i j : Fin n}

def Separate (S : Finset (Edge n)) : Prop :=
  ∀ ⦃e f⦄, e ∈ S → f ∈ S → ∀ ⦃i⦄, e.touch i → f.touch i → e = f

def graph (S : Finset (Edge n)) : (Complete n).Subgraph where
  verts := {i | ∃ e ∈ S, e.touch i}
  Adj i j := ∃ e ∈ S, key e = s(i,j)
  adj_sub := by
    rintro i j ⟨e,_,k⟩
    change i ≠ j
    intro h
    exact key_ne e (k.symm ▸ Sym2.mk_isDiag_iff.mpr h)
  edge_vert := by
    rintro i j ⟨e,h,k⟩
    exact ⟨e,h,Or.imp (fun l => l.1.symm) (fun l => l.2.symm) (Sym2.eq_iff.mp k)⟩
  symm := by
    constructor
    rintro i j ⟨e,h,k⟩
    exact ⟨e,h,k.trans (Sym2.eq_swap ..)⟩

lemma graph_covers (S : Finset (Edge n)) : ∀ i ∈ (graph S).verts, ∃ j, (graph S).Adj i j := by
  rintro i ⟨e,he,rfl|rfl⟩
  · exact ⟨e.r,e,he,rfl⟩
  exact ⟨e.l,e,he,Sym2.eq_swap ..⟩

lemma graph_edges (S : Finset (Edge n)) : (graph S).edgeSet = ↑(S.image key) := by
  ext l
  induction l using Sym2.inductionOn with
  | _ i j =>
    rw [Subgraph.mem_edgeSet,Finset.mem_coe,Finset.mem_image]
    rfl

lemma graph_size (S : Finset (Edge n)) : (graph S).edgeSet.ncard = S.card := by
  rw [graph_edges,Set.ncard_coe_finset,Finset.card_image_of_injective _ key_injective]

lemma incident_key (a : key e = s(i,j)) : e.touch i :=
  Or.imp (fun h => h.1.symm) (fun h => h.2.symm) (Sym2.eq_iff.mp a)

lemma graph_matching (s : Separate S) :
    ∀ i ∈ (graph S).verts, ∀ j k, (graph S).Adj i j → (graph S).Adj i k → j = k := by
  rintro i _ j k ⟨e,he,a⟩ ⟨f,hf,b⟩
  obtain rfl := s he hf (incident_key a) (incident_key b)
  rcases Sym2.eq_iff.mp (a.symm.trans b) with h|h
  · exact h.2
  exact h.2.trans h.1

def fstV (S : Finset (Edge n)) (e : S) : (graph S).verts :=
  ⟨e.val.l,e.val,e.property,Or.inl rfl⟩

def sndV (S : Finset (Edge n)) (e : S) : (graph S).verts :=
  ⟨e.val.r,e.val,e.property,Or.inr rfl⟩

def index (S : Finset (Edge n)) : S ⊕ S → (graph S).verts :=
  Sum.elim (fstV S) (sndV S)

def endpoints (s : Separate S) : (S ⊕ S) ≃ (graph S).verts :=
  Equiv.ofBijective (index S) (by
    constructor
    · rintro (⟨e,h⟩|⟨e,h⟩) (⟨f,k⟩|⟨f,k⟩) a
      · have g : e.l = f.l := congrArg Subtype.val a
        obtain rfl := s h k (Or.inl rfl) (Or.inl g)
        rfl
      · have g : e.l = f.r := congrArg Subtype.val a
        obtain rfl := s h k (Or.inl rfl) (Or.inr g)
        exact (e.ne g).elim
      · have g : e.r = f.l := congrArg Subtype.val a
        obtain rfl := s h k (Or.inr rfl) (Or.inl g)
        exact (e.ne g.symm).elim
      · have g : e.r = f.r := congrArg Subtype.val a
        obtain rfl := s h k (Or.inr rfl) (Or.inr g)
        rfl
    rintro ⟨i,e,h,rfl|rfl⟩
    · exact ⟨.inl ⟨e,h⟩,rfl⟩
    exact ⟨.inr ⟨e,h⟩,rfl⟩)

lemma vertex_count (s : Separate S) : Fintype.card (graph S).verts = 2*S.card := by
  rw [← Fintype.card_congr (endpoints s), Fintype.card_sum,Fintype.card_coe,two_mul]

def readPairs (S : Finset (Edge n)) (z : (graph S).verts → PhasePoint) :
    S → PhasePoint × PhasePoint := fun e => (z (fstV S e),z (sndV S e))

theorem read_preserves (s : Separate S) : MeasurePreserving (readPairs S) volume volume := by
  have a := volume_preserving_arrowCongr' (endpoints s).symm
    (MeasurableEquiv.refl PhasePoint) (MeasurePreserving.id volume)
  have b := volume_measurePreserving_sumPiEquivProdPi (fun _ : S ⊕ S => PhasePoint)
  have c := (volume_measurePreserving_arrowProdEquivProdArrow PhasePoint PhasePoint S).symm
    (MeasurableEquiv.arrowProdEquivProdArrow PhasePoint PhasePoint S)
  exact c.comp (b.comp a)

end
end NewtonI.Descent

