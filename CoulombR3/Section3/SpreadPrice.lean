import CoulombR3.Section3.SpreadRate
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

variable (hit : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ (a.J.map H.hom) S₀)
    (ap : 0 < A) (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (wm : e₀ ∈ S₀) (sel : removed a = selectCut r U B hn hc e₀)

include num ix et vc hit ap pres lic wm sel in
theorem price (u : Case B A hn hc (a.J.map H.hom))
    (l : floorRate (r.hi i j) (a.J.map H.hom) ≤ M)
    (t : f₀ ∈ (a.J.map H.hom).edgeSet)
    (hi : (n:ℝ)^(M-θ) ≤ Section3.total B A (labels hn hc) f₀) :
    let x := rate r (r.hi i j) (a.J.map H.hom)
    (insideCost a.q a.J = 0 ∨ mu₁ ≤ M) ∧
    2*r.lo i j+13*θ+12*coarse r H a.mode * insideCost a.q a.J ≤ x ∧
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      power n (θ-M-x) := by
  unfold rate floorRate at *
  dsimp only
  split
  next h =>
    have c := a.rank_one ((rank_map _ a.conn).le.trans h)
    refine ⟨.inl c,by simpa only [c,Nat.cast_zero,mul_zero,add_zero] using ix.saving,?_⟩
    exact single_price vc hit h ap num.step pres lic wm sel et.le ix.bp.le t hi
  next h =>
    rw [ite_eq_right h] at l
    refine ⟨.inr l,by linarith [num.paid a ix.al.le],?_⟩
    have gt := num.high a
    have v := two_edges vc ap (by linarith [num.pos] : coarse r H a.mode < mu₁)
      (by linarith : coarse r H a.mode < M-θ) t hi (u.resolve_left h) hit.loss
    rw [show θ-M-(mu₁-debt r) = debt r - (M-θ+mu₁) by ring]
    exact ENNReal.ofReal_le_ofReal v

end
end CoulombR3.Section3.Spread
