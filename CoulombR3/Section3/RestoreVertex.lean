import CoulombR3.Section3.RestoreStages
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

def width (D N : ℝ) := 100*D*Real.log N
def firstFee (w : Coordinates.Range) (η v Y D N : ℝ) :=
  4*restFee w η N (width D N) + width D N * unitCost η v Y N
lemma unit_nn (η v : ℝ) (a : 0 ≤ Y) (n : ℕ) : 0 ≤ unitCost η v Y n := by
  unfold unitCost drag R; positivity
lemma width_nn (d : 0 < D) (n1 : 1 < (n:ℝ)) : 0 ≤ width D n := by
  unfold width; positivity [Real.log_pos n1]
lemma first_nn (w : Coordinates.Range) (η v : ℝ) (a : 0 ≤ Y) (dp : 0 < D) (n1 : 1 < (n:ℝ)) :
    0 ≤ firstFee w η v Y D n := by
  have q := width_nn dp n1
  have h := unit_nn η v a n
  unfold firstFee restFee R
  positivity

lemma untouched_mono (o : untouched w B A (2*ε) P x.val (row H x.val))
    (n1 : 1 ≤ (n:ℝ)) (a : 2*ε ≤ η) : untouched w B A η P x.val (row H x.val) :=
  fun j ne m => (o j ne m).trans (Real.rpow_le_rpow_of_exponent_le n1 a)

lemma partial_row {S : Finset (Fin n)} (a : 0 ≤ Y)
    (sub : S ⊆ row H x.val)
    (bd : ((row H x.val).card:ℝ) ≤ width D n)
    (ok : ∀ i ∈ S, mild P Q x.val i η v Y)
    (hs : s₀ ∈ common P Q) (hu : u₀ ∈ common P Q) :
    ‖∑ i ∈ S, ∫ r in s₀..u₀, kick P Q x.val i r‖ ≤ width D n * unitCost η v Y n := by
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i hi => ok i hi s₀ hs u₀ hu)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans bd)
    (unit_nn _ _ a n)

namespace Basic
variable (g : Basic w B U M ε d Z D A η k b c T)
include g

lemma count (x : H.verts) : ((row H x.val).card:ℝ) ≤ width D n :=
  (Nat.cast_le.mpr (count_row H x.val)).trans (graph_size g.hn1 g.dp g.l.chosen)

lemma base (x : H.verts) (hs : s₀ ∈ common P Q) (hu : u₀ ∈ common P Q) :
    ‖resid B P Q x.val s₀ u₀ - (∑ j ∈ row H x.val, ∫ r in s₀..u₀, kick P Q x.val j r)‖ ≤
    4*restFee w η n (width D n) := by
  have n1 := g.hn1.le
  have o := g.edge T.size T.l.one g.l.phys g.l.chosen x.val x.property
  have o' := g.edge T.size T.r.one g.r.phys g.r.chosen x.val x.property
  refine (sub_copies g.l.phys g.r.phys g.left g.right self_out
    (untouched_mono (x:=x) o n1 g.band.2.2.1) (untouched_mono (x:=x) o' n1 g.band.2.2.1)
    (w.hβγ.trans g.γsmall).le n1 hs hu).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold restFee
  exact mul_le_mul_of_nonneg_right (by linarith [g.count x]) (Rp η T.l.positive).le

lemma solo (a : 0 ≤ Y) (h : Held P Q H Y) (empty : ∀ y, ¬ Live c x y)
    (hs : s₀ ∈ common P Q) (hu : u₀ ∈ common P Q) :
    ‖resid B P Q x.val s₀ u₀‖ ≤ firstFee w η (w.ν (c.slot+1)) Y D n := by
  refine (norm_le_norm_sub_add ..).trans (add_le_add (g.base x hs hu)
    (partial_row (x:=x) a (Finset.Subset.refl _) (g.count x) ?_ hs hu))
  intro i hi
  have m := in_row.mp hi
  exact g.cheap a h (y:=⟨i,m.snd_mem⟩) m (empty _)

lemma alone (a : 0 ≤ Y) (h : Held P Q H Y) (r : Live c x y) :
    isolated B P Q x.val y.val (firstFee w η (w.ν (c.slot+1)) Y D n) := by
  intro s hs u hu
  have m : y.val ∈ row H x.val := in_row.mpr (g.inc r.1)
  have z := g.base x hs hu
  rw [← Finset.sum_erase_add _ _ m] at z
  have p := partial_row (x:=x) (v:=w.ν (c.slot+1)) (η:=η) a
    (Finset.erase_subset y.val _) (g.count x) (P:=P) (Q:=Q) (by
      intro i hi
      obtain ⟨ne,q⟩ := Finset.mem_erase.mp hi
      have b := in_row.mp q
      exact g.cheap (x:=x) (y:=⟨i,b.snd_mem⟩) a h b (fun l =>
        ne (congrArg Subtype.val (g.unique g.lane.some l r)))) hs hu
  rw [add_comm,← sub_sub] at z
  exact (norm_le_norm_sub_add ..).trans (add_le_add z p)

end Basic

end
end CoulombR3.Section3.Restoration
