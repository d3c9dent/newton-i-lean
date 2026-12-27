import NewtonI.Chord.Independent

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
namespace Pivot
variable (h : Frame D I)

def tick (p : I → RoughPin) (x : V) := (p (h.idx x)).1

def Apart (δ : ℝ) (p : I → RoughPin) :=
  ∀ i j : I, i ≠ h.slot → j ≠ h.slot → i ≠ j → δ < |(p i).1-(p j).1|

def CanUse (v w : V) := h.free v ∧ Quiet h v w

def Triangle (x y : V) :=
  h.free x ∧ ¬h.free y ∧ ¬h.free (h.pred x) ∧ h.pred x ≠ y

def Outcome (p : I → RoughPin) (δ t : ℝ) (x y : V) :=
  (CanUse h x y ∧ δ^2 ≤ |t-tick h p x|) ∨
  (h.free x ∧ CanUse h (h.pred x) y ∧ |t-tick h p x| < δ^2 ∧
    δ < |tick h p x-tick h p (h.pred x)| ∧ δ^2 ≤ |t-tick h p (h.pred x)|) ∨
  (Triangle h x y ∧ |t-tick h p x| < δ^2)

lemma far (gap : 2*δ^2 ≤ δ) (ap : Apart h δ p) (a : h.free x) (b : h.free y)
    (ne : x ≠ y) (near : |t-tick h p x| < δ^2) :
    δ < |tick h p x-tick h p y| ∧ δ^2 ≤ |t-tick h p y| := by
  have z : δ < |tick h p x-tick h p y| :=
    ap _ _ (idx_ne h a) (idx_ne h b) (diff h a b ne)
  refine ⟨z,?_⟩
  linarith [abs_sub_le (tick h p x) t (tick h p y),abs_sub_comm t (tick h p x)]

lemma choose (gap : 2*δ^2 ≤ δ) (ap : Apart h δ p) (a : h.free x)
    (low₀ : D.dist h.left y ≤ D.dist h.left x ∨ ¬h.free y)
    (ne : x ≠ y) (diff₀ : h.pred x ≠ y) (t : ℝ) :
    Outcome h p δ t x y ∨ Outcome h p δ t y x := by
  have q : Quiet h x y := low₀.elim (fun m => low h a m ne) (ends h y)
  by_cases b : δ^2 ≤ |t-tick h p x|
  · exact .inl (.inl ⟨⟨a,q⟩,b⟩)
  have m := lt_of_not_ge b
  have r₀ (u : h.free (h.pred x)) (v : Quiet h (h.pred x) y) : Outcome h p δ t x y := by
    have d : D.dist h.left (h.pred x) < D.dist h.left x := (h.below x a.1).le
    exact .inr (.inl ⟨a,⟨u,v⟩,m,far h gap ap a u
      (fun e => d.ne (congrArg (D.dist h.left) e.symm)) m⟩)
  by_cases f : h.free y
  · have r₁ (v : Quiet h y x) : Outcome h p δ t y x :=
      .inl ⟨⟨f,v⟩,(far h gap ap a f ne m).2⟩
    rcases le_or_gt (D.dist h.left x) (D.dist h.left y) with e|e
    · exact .inr (r₁ (low h f e ne.symm))
    by_cases u : h.free (h.pred x)
    · have k := h.below x a.1
      exact .inl (r₀ u (low h u (by omega) diff₀))
    exact .inr (r₁ (previous h f a ne.symm (ends h _ u)))
  by_cases u : h.free (h.pred x)
  · exact .inl (r₀ u (ends h _ f))
  exact .inl (.inr (.inr ⟨⟨a,f,u,diff₀⟩,m⟩))
end Pivot

end
end NewtonI.Chord
