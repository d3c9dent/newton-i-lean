import NewtonI.Coarse.Play
import NewtonI.Coarse.Spread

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

open Restoration (linkAt no_repeat)
open Rough PinMoment

lemma spread_bound {k : ℕ} {M : ℝ} (g : Large P.N (allowance bg A.n))
    (m : M ≤ allowance bg A.n) (a : (k:ℝ) ≤ allowance bg A.n) :
    M * (2*((k:ℝ)+1)*(2*slip P.N)+k*(4*(2*slip P.N))) ≤ TreeVolume.allowance P.N / 2 := by
  have t := g.fixed (a:=2) (by norm_num) (by norm_num)
  have l := g.fixed (a:=4) (by norm_num) (by norm_num)
  have z := g.unit (Nat.cast_nonneg k) a
  have y := g.unit g.xp.le le_rfl
  have u := z.add (g.fixed zero_le_one (by norm_num))
  have q := t.mul (y.mul (((t.mul u).mul t).add (z.mul (l.mul t))))
  have d := (q.up (by decide : 1+(1+(1+(1+1+1)+1+(1+(1+1))+1)) ≤ 10000)).bound.trans g.power
  have h := slip_pos P
  refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans (b := (2 * (allowance bg A.n * (2*((k:ℝ)+1)*2+k*(4*2))))*slip P.N)
    (by apply le_of_eq;ring) ?_
  refine (mul_le_mul_of_nonneg_right d h.le).trans ?_
  rw [slip,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)

include r₁ run₁ in
theorem Played.reach (g : Large P.N (allowance bg A.n)) (hs : s ∈ P.P.J) (y : H.verts) :
    errAt P y (Y₁ y) s ≤ TreeVolume.allowance P.N / 2 := by
  obtain ⟨W,h⟩ := (r₁.scheme.isTree.connected x y).exists_isPath
  let f : ℕ → H.verts := W.getVert
  let times := fun r => max (tick v (f r) (f (r+1))) 0
  have inj : InjOn f (Iic W.length) := h.getVert_injOn
  have j (l) (hl : l < W.length) : q.tree.Adj (f l) (f (l+1)) := W.adj_getVert_succ hl
  have adj (l) (hl : l < W.length) : H.Adj (f l) (f (l+1)) := r₁.scheme.within (j l hl)
  have size : W.length ≤ (edges H.coe).card := by
    rw [← Finset.card_range W.length]
    exact Finset.card_le_card_of_injOn (linkAt f)
      (fun i hi => edges_iff.mpr (adj i (Finset.mem_range.mp hi))) (no_repeat inj)
  have ns := (Nat.cast_le (α:=ℝ) |>.mpr size).trans (card_limit r₁.ready.selected ch.hc)
  have tr : pathVar W.length times ≤ trackCost bg Mp ch.B * A.T :=
    r₁.ready.tracks _ (fun i => (f i).val) (fun _ hi _ hj e => inj hi hj (Subtype.ext e)) adj
  have nn : 0 ≤ pathVar W.length times := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have t (l) (hl : l < W.length) : times l ∈ P.P.J := by
    unfold times
    rw [tick_edge (j _ hl)]
    exact (r₁.timing _).2
  have z : errAt P (f 0) (Y₁ (f 0)) ((lay p l q v t₀).anchor x) = 0 := by
    rw [show f 0 = x from W.getVert_zero]
    exact Played.start r₁ run₁
  have slip0 := slip_pos P
  have e := spread (A:=A) (k:=W.length) (fun l s => errAt P (f l) (Y₁ (f l)) s)
    times (by positivity : 0 ≤ 4*(2*slip P.N)) (by positivity : 0 ≤ 2*slip P.N) (nn.trans tr)
    (P.P.duration.trans (r₁.time.ge.trans r₁.ht)) (r₁.anchor x)
    hs t tr z (fun _ _ _ => err_nn ..)
    (fun i _ hs _ ht => advance _ run₁.field (run₁.signal (f i)) hs ht)
    (fun i hi => Played.next r₁ run₁ (j i hi))
  rw [show f W.length = y from W.getVert_length] at e
  refine e.trans (spread_bound g ?_ ?_)
  · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Restore.rate_nn A))).trans
      (r₁.room.origin.trans (pin_le P bg 0))
    linarith only [Nat.cast_nonneg (α:=ℝ) (Gcut bg)]
  have w := r₁.room.walk.trans (pin_le P bg 0)
  linarith only [ns,w,Nat.cast_nonneg (α:=ℝ) W.length]

end
end NewtonI.Coarse

