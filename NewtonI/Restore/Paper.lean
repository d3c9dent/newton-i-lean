import NewtonI.Restore.Large

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (stepTime length count_trail change_cost duration_cost linkAt no_repeat)
variable {L : Layout H.verts} {C U M s₀ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {m j' : ℕ}

/-- Newton-I, restoring a bridge. The exterior states may be unrelated.
The constant does not depend on the prefixes, their graph or the particle count. -/
theorem p_restore (s : Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    {v : FixedLabels p} (r : Records P bg p v) (r' : Records Q bg p v)
    (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C)
    (hd : Band bg d) (rate : AtRate bg p l d) (root : p.z x = x)
    (g : ReadSame P Q (gaugeAt p l u t₀) x)
    (c : 0 ≤ C) (close : Close P Q p u (C*coarse P.N d)) :
    let Y := coefficient bg (trackCost bg Mp ch.B) C * coarse P.N d
    Held P Q H.verts Y ∧ Residual P Q H (transferFee bg p P.N d Y) := by
  obtain ⟨cells,angles⟩ := recorded_agree r r'
  exact recover_with_fee a b s.toTuned g cells angles (s.room _ a.script.valid.1 m P a.choice)
    bulk hd rate root c close

theorem p_restore_measured (s : Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    {v : FixedLabels p} (r : Records P bg p v) (r' : Records Q bg p v)
    (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C)
    (hd : Band bg d) (rate : AtRate bg p l d) (root : p.z x = x)
    {b₁ b₂ : CoulombR3.Section2.Particles.State A.n}
    {y₁ y₂ : Phases H.verts} (eq : P.P.x = fill b₁ y₁) (eq' : Q.P.x = fill b₂ y₂)
    (same : ∀ i, i = x ∨ (gaugeAt p l u t₀).parent i ≠ none →
      NewtonI.Coordinates.measure (gaugeAt p l u t₀) b₁ y₁ i =
      NewtonI.Coordinates.measure (gaugeAt p l u t₀) b₂ y₂ i)
    (c : 0 ≤ C) (close : Close P Q p u (C*coarse P.N d)) :
    Held P Q H.verts (coefficient bg (trackCost bg Mp ch.B) C * coarse P.N d) := by
  refine (p_restore s m a b r r' bulk hd rate root ?_ c close).1
  intro i hi
  have hp : (gaugeAt p l u t₀).Fits P.P.s := fun j => (a.fits b j).trans (min_le_left ..)
  have hq : (gaugeAt p l u t₀).Fits Q.P.s := fun j => (a.fits b j).trans (min_le_right ..)
  rw [← read_eq eq hp,← read_eq eq' hq]
  exact same i hi

theorem p_restore_uniform (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀) :
    ∃ η, ∃ h : 0 < η, η ≤ err ∧ ∃ ch : FixedChoice bg η h,
      (∀ n ≥ ch.N0, Equipped bg ch Mp C₀ n) ∧
      ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ n ≥ ch.N0, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ {P Q : Trial A} {H : Full A.n} {p : PinLedger.Plan H} {l u t₀}
        {v : FixedLabels p} {x : H.verts} {d : ℝ},
        Ready P ch Mp C₀ p l u t₀ → Ready Q ch Mp C₀ p l u t₀ →
        Records P bg p v → Records Q bg p v →
        (∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C) →
        Band bg d → AtRate bg p l d → p.z x = x → ReadSame P Q (gaugeAt p l u t₀) x →
        Close P Q p u (C*coarse P.N d) →
        Held P Q H.verts (K*coarse P.N d) := by
  obtain ⟨ch,t⟩ := equip bg he Mp hc
  refine ⟨_,chosen_pos bg he,chosen_le bg err,ch,t,fun C c =>
    ⟨_,coeff_pos bg (trackCost bg Mp ch.B) c,?_⟩⟩
  intro n hn A m P Q H p l u t₀ v x d a b r r' bulk hd rate root g close
  obtain rfl := m.1
  exact (p_restore (t _ hn) m a b r r' bulk hd rate root g c close).1
end
end NewtonI.Restore

