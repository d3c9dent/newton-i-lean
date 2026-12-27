import CoulombR3.Section3.SpreadOccurrence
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

structure Indices (r : Coordinates.Range) (b₀ θ : ℝ) (k i j : ℕ) : Prop where
  row : i ≤ r.g
  col : j < r.J
  ap : 0 < r.lo i j
  al : r.lo i j < r.α
  low : b₀ ≤ r.hi i j
  bp : 0 < r.hi i j
  bl : r.hi i j < r.p.lam/10
  sz : Sync.size r.g (r.hi i j) ≤ k
  ak : r.lo i j*(Sync.size r.g (r.hi i j) : ℝ) < min r.α (1/100)
  saving : 2*r.lo i j+13*θ ≤ r.hi i j

lemma trigger (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc) (ap : 0 < A)
    (grow : Growth r D₀ Z b₀ η k n) (ix : Indices r b₀ θ k i j)
    (occ : Stop.cycleEnd r B A (labels hn hc) i j) :
    ∃ I Y S, Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I Y S := by
  unfold Stop.cycleEnd at occ
  rw [(Specification.track ap pr).size, Real.rpow_neg (Nat.cast_nonneg n) (2*r.lo i j)] at occ
  obtain ⟨S,cy,h,t,test⟩ := occ
  have num : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  let w := Section3.total B A (labels hn hc)
  let m := Sync.size r.g (r.hi i j)
  have build (I : Full n) (c : I.Connected) (sz : I.edgeSet.ncard ≤ m)
      (lo : ∀ e ∈ I.edgeSet, (n:ℝ)^(-r.lo i j) ≤ w e)
      (sub : (↑S : Set _) ⊆ I.edgeSet)
      (one : graphNullity I.coe ≤ 1 → I.edgeSet = ↑S ∧ ∀ e ∈ S, (n:ℝ)^(r.hi i j) ≤ w e) :
      ∃ Y, Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I Y S := by
    have seed : Reduction.Seed n w k I :=
      ⟨c,fun e p => (Real.rpow_pos_of_pos (zero_lt_one.trans num) _).trans_le (lo _ p),
        sz.trans (ix.sz.trans (by omega)),
        cycle_loss num ix.ap.le (ix.ak.le.trans (min_le_right ..)) sz lo⟩
    obtain ⟨Y,g⟩ := grow ap pr I seed
    refine ⟨Y,seed,g,cycle_seed_loss num ix.ap (ix.ak.le.trans (min_le_left ..)) sz w lo,
      cy,sub,?_,one,fun _ => t⟩
    have inj : Injective I.hom := fun _ _ h => Subtype.ext h
    obtain ⟨E,u,_⟩ := pullloop inj cy (by
      intro x y s
      have b : I.Adj x y := sub s
      exact ⟨⟨_,I.edge_vert b⟩,⟨_,I.edge_vert b.symm⟩,b,rfl,rfl⟩)
    exact cycle_rank u
  rcases test with ⟨sz,large⟩|⟨I,c,sz,rk,sub,lo⟩
  · obtain ⟨x,p,cyc,eq₀⟩ := cy
    have eq : (↑S : Set _) = p.toSubgraph.edgeSet := by
      ext; simp [eq₀,Walk.edgeSet]
    obtain ⟨Y,g⟩ := build p.toSubgraph p.toSubgraph_connected
      (by rw [←eq,Set.ncard_coe_finset]; exact sz)
      (fun e m => (Real.rpow_le_rpow_of_exponent_le num.le
        (by linarith [ix.ap,ix.bp] : -r.lo i j ≤ r.hi i j)).trans (large e (eq.ge m)))
      eq.le (fun _ => ⟨eq.symm,large⟩)
    exact ⟨_,_,_,g⟩
  · obtain ⟨Y,g⟩ := build I c sz lo sub (fun h => by omega)
    exact ⟨_,_,_,g⟩

end
end CoulombR3.Section3.Spread
