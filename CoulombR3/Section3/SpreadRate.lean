import CoulombR3.Section3.SpreadEnroll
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

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

def Unmarked (r : Coordinates.Range) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (D : Full n) :=
  ∀ e ∈ D.edgeSet, e ∉ Pins.actualF (labels hn hc) r.ν

include vc in
lemma unmarked_clear (u : Unmarked r hn hc (a.J.map H.hom)) : clear a := by
  intro j h
  have m : label a.q j.val ∈ (a.J.map H.hom).edgeSet := by
    rw [Subgraph.edgeSet_map]
    exact ⟨_,j.2,rfl⟩
  exact u _ m ((vc.2.2.1 _ (mem_label a.span _)).mpr h)

def Case (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (D : Full n) :=
  graphNullity D.coe ≤ 1 ∨ Two D (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)

def rate (r : Coordinates.Range) (b₁ : ℝ) (D : Full n) :=
  if graphNullity D.coe ≤ 1 then b₁ else mu₁-debt r
def floorRate (b₁ : ℝ) (D : Full n) :=
  if graphNullity D.coe ≤ 1 then b₁ else mu₁

include num ix occ in
lemma obtain_level (u : Case B A hn hc D₁) :
    ∃ s : Fin (countM θ), 0 ≤ level s ∧ η ≤ level s ∧ floorRate (r.hi i j) D₁ ≤ level s ∧
      (SmallEdges B A (level s) hn hc D₁ ∨ 1 ≤ level s) ∧
      ∃ e ∈ D₁.edgeSet, (n:ℝ)^(level s-θ) ≤ Section3.total B A (labels hn hc) e := by
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have pos := num.pos
  have l : θ ≤ mu₁ := by linarith [num.funds.2.2, show 0 < mu₁ by norm_num [mu₁]]
  have lb : θ ≤ floorRate (r.hi i j) D₁ := by
    unfold floorRate;split
    · linarith [ix.saving,ix.ap]
    exact l
  have ub : floorRate (r.hi i j) D₁ ≤ 1 := by
    unfold floorRate;split
    · linarith [ix.bl,r.hz,r.hu']
    norm_num [mu₁]
  have low : ∃ e ∈ D₁.edgeSet, (n:ℝ)^(floorRate (r.hi i j) D₁) ≤ Section3.total B A (labels hn hc) e := by
    unfold floorRate;split
    next h =>
      obtain ⟨e,v⟩ := Finset.card_pos.mp (by have := loop_card occ.cy;omega : 0 < S₀.card)
      exact ⟨_,occ.subset v,(occ.one h).2 e v⟩
    next h =>
      obtain ⟨e,m,_,_,_,l,_⟩ := u.resolve_left h
      exact ⟨_,m,l⟩
  obtain ⟨s,t,y⟩ := levels pos one low ub (pos.trans_le lb)
  exact ⟨s,(pos.le.trans lb).trans t,(num.grow.trans lb).trans t,t,y⟩

end
end CoulombR3.Section3.Spread
