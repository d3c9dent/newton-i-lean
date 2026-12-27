import NewtonI.Restore.Read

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

structure Route (bg : Background) (P Q : Trial A) (p : PinLedger.Plan H) (u : PairId A.n → ℝ)
    (L : Layout H.verts) (U M : ℝ) : Prop where
  stamp : ∀ {x y : H.verts}, H.Adj x y → clock H u s(x,y) ∈ P.commonSet Q
  fit : L.Fits (P.commonTime Q)
  sub : p.M ≤ p.U
  budget : (edges p.M).card ≤ (Gcut bg)
  limit : (p.L.toFinset.card:ℝ) ≤ ((2*(Gcut bg):ℕ):ℝ)
  graph : ((edges H.coe).card:ℝ) ≤ M
  tracks : Pins.Tracks H A.T u U
  fixed : ∀ i j : H.verts, p.U.Adj i j → rel P Q i j (atEdge p u L i j) = 0

lemma apart (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) : |t-s| ≤ 1 :=
  Slow.dist_unit (Slow.unit P (P.common_left Q ht)) (Slow.unit P (P.common_left Q hs))

namespace Route
variable (h : Route bg P Q p u L U M)
include h

lemma landing (a : H.Adj x y') : atEdge p u L x y' ∈ P.commonSet Q := by
  unfold atEdge
  split
  · exact ⟨le_max_right ..,h.fit _⟩
  exact h.stamp (x:=x) (y:=y') a

lemma travel (a : s₀ ∈ P.commonSet Q) (f : ℕ → H.verts) {l : ℕ} (s : InjOn f (Iic l))
    (step : ∀ i < l, H.Adj (f i) (f (i+1))) :
    (∑ i ∈ Finset.range l, length s₀ (fun j => atEdge p u L (f j) (f (j+1))) i) ≤
      1 + U * A.T + 2*(Gcut bg) := by
  let t := fun i => clock H u s(f i,f (i+1))
  let τ := fun i => atEdge p u L (f i) (f (i+1))
  have v : pathVar l t ≤ U * A.T :=
    h.tracks l (fun i => (f i).val) (fun _ hi _ hj q => s hi hj (Subtype.ext q)) step

  have d := count_trail s (edges p.M) (fun i => |τ i - t i|) zero_le_one
    (fun i hi => apart (h.stamp (x:=f i) (y:=f (i+1)) (step i hi)) (h.landing (x:=f i) (y':=f (i+1)) (step i hi))) (fun i _ q => by
      have n : ¬ p.M.Adj (f i) (f (i+1)) := fun e => q (edges_iff.mpr e)
      simp [τ,atEdge,n,t])
  have q : (∑ i ∈ Finset.range l, |τ i-t i|) ≤ (Gcut bg:ℝ) :=
    d.trans (by rw [mul_one]; exact_mod_cast h.budget)
  have u := (change_cost l τ t).trans (add_le_add v (mul_le_mul_of_nonneg_left q (by norm_num)))
  by_cases l0 : 0 < l
  · have a₀ : |τ 0 - s₀| ≤ 1 := apart a (h.landing (x:=f 0) (y':=f 1) (step 0 l0))
    exact (duration_cost l s₀ τ).trans ((add_le_add a₀ u).trans_eq (by ring))
  have a₀ : 0 ≤ pathVar l t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [show l = 0 by omega]
  simp only [Finset.range_zero,Finset.sum_empty]
  linarith [Nat.cast_nonneg (α:=ℝ) (Gcut bg)]


end Route

end
end NewtonI.Restore

