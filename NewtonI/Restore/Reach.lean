import NewtonI.Restore.Travel
import CoulombR3.Section3.RestorePropagate
import NewtonI.Coordinates.Admit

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

def originCost (bg : Background) (A : Cover.Family) (U : ℝ) :=
  Real.exp (rate A * (1 + U * A.T + 2 * (Gcut bg : ℝ) + 1))

def Bridges (P Q : Trial A) (p : PinLedger.Plan H) (u : PairId A.n → ℝ)
    (J : SimpleGraph H.verts) (C : ℝ) :=
  ∀ i j : H.verts, J.Adj i j → ¬ p.U.Adj i j →
    rel P Q i.val j.val (clock H u s(i,j)) ≤ C

theorem Route.reach (g : Route bg P Q p u L U M) (d₀ : 0 ≤ D) (r : Residual P Q H D)
    (cc : 0 ≤ C) {J : SimpleGraph H.verts} (sub : J ≤ H.coe)
    (con : J.Connected) (cross : Bridges P Q p u J C) {s : ℝ}
    (hs : s ∈ P.commonSet Q) (zero : phase P Q x s = 0)
    (y : H.verts) (hu : u₀ ∈ P.commonSet Q) :
    phase P Q y u₀ ≤ originCost bg A U * (2*(M+1)*D+((2*(Gcut bg):ℕ):ℝ)*C) := by
  obtain ⟨W,path⟩ := (con x y).exists_isPath
  let f : ℕ → H.verts := W.getVert
  let τ := fun i => atEdge p u L (f i) (f (i+1))
  let m := fun i => rel P Q (f i) (f (i+1)) (τ i)
  have s₁ : InjOn f (Iic W.length) := path.getVert_injOn
  have j (i) (hi : i < W.length) : J.Adj (f i) (f (i+1)) := W.adj_getVert_succ hi
  have a (i) (hi : i < W.length) : H.Adj (f i) (f (i+1)) := sub (j i hi)
  have n : W.length ≤ (edges H.coe).card := by
    rw [← Finset.card_range W.length]
    exact Finset.card_le_card_of_injOn (linkAt f)
      (fun i hi => edges_iff.mpr (a i (Finset.mem_range.mp hi))) (no_repeat s₁)
  have ns := (Nat.cast_le (α:=ℝ) |>.mpr n).trans g.graph
  have clear (i) (_hi : i < W.length) (l : p.U.Adj (f i) (f (i+1))) : m i = 0 := by
    exact g.fixed _ _ l
  have each (i) (hi : i < W.length) : m i ≤ C := by
    by_cases l : p.U.Adj (f i) (f (i+1))
    · exact (clear i hi l).trans_le cc
    have nq : ¬ p.M.Adj (f i) (f (i+1)) := fun q => l (g.sub q)
    simpa only [m,τ,atEdge,ite_eq_right nq] using cross _ _ (j i hi) l
  have cp := count_trail s₁ p.L.toFinset m cc each (by
    intro i hi n
    apply clear i hi
    change s(f i,f (i+1)) ∈ p.U.edgeSet
    rw [PinLedger.Plan.U,edgeSet_deleteEdges]
    exact ⟨a i hi,fun h => n (List.mem_toFinset.mpr h)⟩)
  have bound := cp.trans (mul_le_mul_of_nonneg_right g.limit cc)
  have z : phase P Q (f 0) s = 0 := by simpa only [f,Walk.getVert_zero] using zero
  have u := chain d₀ r hs hu f τ m z (fun i hi => g.landing (x:=f i) (y':=f (i+1)) (a i hi))
    (fun _ _ => le_rfl) (g.travel hs f s₁ a) bound
  have e : f W.length = y := W.getVert_length
  rw [e] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left ns _) (by norm_num)) d₀)
    _) (Real.exp_pos _).le)

end
end NewtonI.Restore
