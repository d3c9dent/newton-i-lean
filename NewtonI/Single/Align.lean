import NewtonI.Single.Snapshot

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {h f : Ed q} {b : H.verts}
variable {mode : Special} {cl : Times q → ℝ}
variable {board : Desk q (o.father h)} {δ : ℝ} {g' : H.verts → RoughPin}

lemma snapshots_agree
    (a : Snapshot P bg o h mode δ cl use board B D g z₃)
    (c : Snapshot Q bg o h mode δ cl use board B D g' z₃)
    (co : clocks o g = clocks o g') (eq : g (o.child h) = g' (o.child h))
    (same : ∀ i, ¬ loose (o.father h) (o.child h) i → ∀ t,
        board.path B D (g,z₃) i t = board.path B D (g',z₃) i t)
    (p : s ∈ P.P.J) (q₀ : s ∈ Q.P.J) {i j : Fin A.n}
    (m : Sides (physicalEdge P q h) i j) :
    ‖P.P.y i j s-Q.P.y i j s‖ ≤ P.G.Q (physicalEdge P q h) * ratio P.N := by
  have h₁ := c.time
  have h₂ := c.pin
  have h₃ := c.at_h
  have h₄ := c.value
  rw [←co] at h₁ h₂ h₃ h₄
  rw [←eq] at h₄
  have u := zero_phase (a.value.trans h₄.symm)
  have v := precision a.rate c.rate a.pin h₂ (a.at_h.kind h₃) (common_time a.time h₁)
    (common_time p q₀) u.1 u.2 (same_positions a c same)
  unfold Slow.x at v
  rcases m with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at v
  · exact v
  have p : P.P.y j i s-Q.P.y j i s = -(P.P.y i j s-Q.P.y i j s) := by
    change (P.P.X j s-P.P.X i s)-(Q.P.X j s-Q.P.X i s) =
      -((P.P.X i s-P.P.X j s)-(Q.P.X i s-Q.P.X j s))
    abel
  rwa [p,norm_neg] at v

def CloseShot (bg : Physical.Background) (o : Orientation q) (h f : Ed q) (b : H.verts)
    (mode : Special) (δ : ℝ) (cl : Times q → ℝ) (use : Set (Ed q))
    (board : Desk q (o.father h)) (B : Kit) (D : RoughSpatialField)
    (z : PhasePoint) (g : H.verts → RoughPin) :=
  ∃ P : Trial A, Snapshot P bg o h mode δ cl use board B D g z ∧
    ∃ t, Encounter P bg (physicalEdge P q h) (o.father f) b (o.child f)
      (g (o.child f)).1 (g (o.child h)).1 t (g (o.child f)).2.2

variable {E : Set (H.verts → RoughPin)}
lemma narrow (form : Form o h f b) (plain : Plain board (o.child f))
    (cost : ∀ g ∈ E, floorU A.n ≤ ‖(g (o.child f)).2.2‖ →
      CloseShot bg o h f b mode δ cl use board B D z₃ g) (p : H.verts → RoughPin) (t : ℝ) (z : R3) :
    Narrow A.n {v | update p (o.child f) (t,z,v) ∈ E} := by
  let G := fun v : R3 => update p (o.child f) (t,z,v)
  have get (v) (h₁ : G v ∈ E) (k : floorU A.n ≤ ‖v‖) := cost _ h₁
    (by unfold G;rw [update_self]; exact k)
  by_cases g₀ : ∃ v, G v ∈ E ∧ floorU A.n ≤ ‖v‖
  · obtain ⟨w',e',k'⟩ := g₀
    obtain ⟨Q,c,r,enc'⟩ := get w' e' k'
    refine ⟨Q.P.y (o.father f) b t,?_⟩
    intro v e k
    obtain ⟨P,a,r₀,enc⟩ := get v e k
    simp only [G,update_self] at enc enc'
    refine enc.axial (snapshots_agree a c ?_ ?_ ?_ enc.f.1 enc'.f.1 (form.order P))
    · funext j
      change (G v (o.child j)).1 = (G w' (o.child j)).1
      by_cases e₁ : o.child j = o.child f
      · simp [G,e₁]
      simp [G,update_of_ne e₁]
    · simp only [G,update_of_ne form.free.2.symm]
    intro i hi u
    have k : Outside board (o.child f) i := fun m =>
      fixed_pair board.tree (father_adj o h) _ hi _ m form.free
    exact (static_path plain k _).trans (static_path plain k _).symm
  exact ⟨0,fun v e k => (g₀ ⟨v,e,k⟩).elim⟩

end
end NewtonI.Coarse.Single
