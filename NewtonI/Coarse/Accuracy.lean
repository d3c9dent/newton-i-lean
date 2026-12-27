import NewtonI.Coarse.Reach

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (run₁ : Played B P x o v z₂ D F₁ Y₁ Z ((lay p l q v t₀).anchor x))

open Restoration (castPin)
def phaseAt (P : Trial A) (i : Fin A.n) (t : ℝ) :=
  castPin t (P.P.z (max t 0) i)

include r₁ run₁ in
theorem Played.roughaccurate (a : Rough.Large P.N (allowance bg A.n))
    (y : H.verts) (s : ℝ) (hs : s ∈ Icc (-B.Tbar) P.P.s) :
    ‖(phaseAt P y s).1-(Y₁ y).x s‖ + ‖(phaseAt P y s).2-(Y₁ y).v s‖ ≤ TreeVolume.allowance P.N := by
  have m : max s 0 ∈ Icc 0 P.P.s := ⟨le_max_right ..,max_le hs.2 P.P.origin⟩
  have p := Played.reach r₁ run₁ a m y
  have c := free_leg (Y₁ y) run₁.field (run₁.signal y) (show s ∈ B.interval from
    ⟨hs.1,hs.2.trans (P.P.duration.trans_eq r₁.time.symm)⟩)
  have low : -1 ≤ s := (neg_le_neg (B.span.trans r₁.ht)).trans hs.1
  have b : |min s 0| ≤ 1 := abs_le.mpr ⟨le_min low (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let z := P.P.z (max s 0) y - vector (Y₁ y) (max s 0)
  change ‖(phaseAt P y s - vector (Y₁ y) s).1‖ + ‖(phaseAt P y s - vector (Y₁ y) s).2‖ ≤ _
  rw [c,phaseAt,←Kick.cast_sub]
  change ‖z.1+min s 0 • z.2‖+‖z.2‖ ≤ _
  have f : ‖min s 0 • z.2‖ ≤ ‖z.2‖ := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) b
  change ‖z.1‖ + ‖z.2‖ ≤ _ at p
  exact (add_le_add (norm_add_le ..) le_rfl).trans (by linarith only [f,p,norm_nonneg z.1])

include r₁ run₁ in
lemma Played.close (a : Rough.Large P.N (allowance bg A.n)) (y : H.verts)
    (hs : s ∈ Icc 0 P.P.s) :
    ‖P.P.z s y - vector (Y₁ y) s‖ ≤ TreeVolume.allowance P.N := by
  rw [Prod.norm_def]
  have p := Played.roughaccurate r₁ run₁ a y s
    ⟨(neg_nonpos.mpr B.early.le).trans hs.1,hs.2⟩
  rw [phaseAt,cast_zero _ hs.1,max_eq_left hs.1] at p
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans p

end
end NewtonI.Coarse
