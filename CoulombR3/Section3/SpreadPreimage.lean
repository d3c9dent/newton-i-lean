import CoulombR3.Section3.SpreadTransaction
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

variable {T : SimpleGraph I} {f : G →g T}

def Linked (f : G →g T) (i j : I) :=
  ∃ u v, G.Adj u v ∧ f u = i ∧ f v = j

lemma pullwalk (inj : Injective f) {i j : I} (p : T.Walk i j)
    (e : ∀ i j, s(i,j) ∈ p.edges → Linked f i j) (u v : V) (h : f u = i) (k : f v = j) :
    ∃ q : G.Walk u v, (q.map f).copy h k = p := by
  induction p generalizing u with
  | @nil i =>
    have z := inj (h.trans k.symm)
    subst u
    subst i
    exact ⟨.nil,rfl⟩
  | @cons i j l a p ih =>
    obtain ⟨x,y,r,h₁,h₂⟩ := e i j (by simp)
    have z := inj (h₁.trans h.symm)
    subst x
    subst i j l
    obtain ⟨q,w⟩ := ih (fun i j m => e i j (by simp [m])) y rfl rfl
    change q.map f = p at w
    subst p
    exact ⟨.cons r q,rfl⟩

lemma pullloop [DecidableEq I] (inj : Injective f) {S : Finset (Sym2 I)}
    (cy : loopSet T S) (e : ∀ i j, s(i,j) ∈ S → Linked f i j) :
    ∃ E, loopSet G E ∧ E.image (Sym2.map f) = S := by
  obtain ⟨i,p,c,rfl⟩ := cy
  have hit : i ∈ Set.range f := by
    cases p with
    | nil => simp at c
    | @cons _ j _ h p =>
      obtain ⟨u,_,_,b,_⟩ := e i j (by simp)
      exact ⟨u,b⟩
  obtain ⟨x,rfl⟩ := hit
  obtain ⟨q,w⟩ := pullwalk inj p (fun i j m => e i j (by simpa using m)) x x rfl rfl
  change q.map f = p at w
  subst p
  refine ⟨_,⟨_,q,c.of_map,rfl⟩,?_⟩
  rw [Walk.edges_map]
  ext
  simp

end
end CoulombR3.Section3.Spread
