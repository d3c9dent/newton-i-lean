import CoulombR3.Section3.NearReserve
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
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

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

def At (Y : Full n) (i : ℕ) (x : Fin n) :=
  ∃ u : Y.verts, u.val = x ∧ ((Fintype.equivFin Y.verts) u).val = i

lemma At.unique {x y : Fin n} (p : At Y i x) (q : At Y i y) : x = y := by
  obtain ⟨x,rfl,v⟩ := p
  obtain ⟨y,rfl,u⟩ := q
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext (v.trans u.symm)))

lemma at_index (m : Fintype.card Y.verts ≤ l) {x : Fin n} (p : x ∈ Y.verts) :
    ∃ i : Fin l, At Y i.val x :=
  let v := (Fintype.equivFin Y.verts) ⟨x,p⟩
  ⟨⟨v.val,v.isLt.trans_le m⟩,⟨x,p⟩,rfl,rfl⟩

lemma size {g : ℕ} (con : Y.Connected) (card : Y.edgeSet.ncard ≤ g) :
    Fintype.card Y.verts ≤ g+1 := by
  have c := con.coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_coe_set_eq,coe_edgeSet_ncard] at c
  exact c.trans (Nat.add_le_add_right card 1)

abbrev Address (l : ℕ) := Fin l × Fin l
def Matches (a : Route r H) (j : Address l) (h : Mount a) :=
  At (a.J.map H.hom) j.1.val (code a h.left) ∧ At (a.J.map H.hom) j.2.val (code a h.right)
def Locates (Y : Full n) (j : Address l) (e : LocalEdge P) :=
  At Y j.1.val e.left ∧ At Y j.2.val e.right

lemma locates (m : Fintype.card Y.verts ≤ l) (w : name e ∈ Y.edgeSet) :
    ∃ j : Address l, Locates Y j e := by
  have t : Y.Adj e.left e.right := w
  obtain ⟨i,p⟩ := at_index m (Y.edge_vert t)
  obtain ⟨j,q⟩ := at_index m (Y.edge_vert t.symm)
  exact ⟨(i,j),p,q⟩

lemma matches_iff {j : Address l} (m : Locates (a.J.map H.hom) j e) (h : Mount a) :
    Matches a j h ↔ h.Attached e := by
  refine ⟨fun v => ⟨v.1.unique m.1,v.2.unique m.2⟩,fun v => ?_⟩
  unfold Matches
  rw [v.1,v.2];exact m

abbrev Slot (l n : ℕ) := Address l × Bin n
lemma slots (l : ℕ) (p : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Slot l n):ℝ) ≤ (n:ℝ)^θ := by
  have z := ((Mild.const (show ((l:ℝ≥0∞)*l) ≠ ⊤ by finiteness)).mul Mild.bins) θ p
  filter_upwards [z] with n h
  have t := ENNReal.toReal_mono (show power n θ ≠ ⊤ from ENNReal.ofReal_ne_top) h
  simpa only [Slot,Address,Bin,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    FirstEquality.power,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (Real.rpow_nonneg
      (Nat.cast_nonneg (α:=ℝ) n) θ)] using t

end
end CoulombR3.Section3.NearAngle
