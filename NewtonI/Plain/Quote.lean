import NewtonI.Plain.Budget
import CoulombR3.Section3.PlainSummation

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
variable {F : NewtonBackground} {J : ℝ≥0∞}

structure Quote (F : NewtonBackground) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ a : ℝ) (J : ℝ≥0∞) : Prop where
  two : 2 ≤ J
  word : (40 : ℝ≥0∞)^(Gcut bg+1) ≤ J
  cap : Descent.cap F ≤ J
  spread : spreadLoss bg Mp ch.B ≤ J
  speed : ENNReal.ofReal (stepV bg h₀ C₀ ^ 8) ≤ J
  mass : ENNReal.ofReal (fixedMass ch a) ≤ J
  root : boxFee bg h₀ C₀ ≤ J
  bin : rent ch a ≤ J
  rough : (8*roughEdgeCost (fixedMass ch a))^(Gcut bg+1) ≤ J
  fin : J ≠ ⊤

lemma quote (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ J, Quote F ch Mp C₀ a J := by
  let x0 : ℝ≥0∞ := 2
  let x1 : ℝ≥0∞ := (40 : ℝ≥0∞)^(Gcut bg+1)
  let x2 : ℝ≥0∞ := Descent.cap F
  let x3 : ℝ≥0∞ := spreadLoss bg Mp ch.B
  let x4 : ℝ≥0∞ := ENNReal.ofReal (stepV bg h₀ C₀ ^ 8)
  let x5 : ℝ≥0∞ := ENNReal.ofReal (fixedMass ch a)
  let x6 : ℝ≥0∞ := boxFee bg h₀ C₀
  let x7 : ℝ≥0∞ := rent ch a
  let x8 : ℝ≥0∞ := (8*roughEdgeCost (fixedMass ch a))^(Gcut bg+1)
  let L : Finset ℝ≥0∞ := {x0,x1,x2,x3,x4,x5,x6,x7,x8}
  refine ⟨L.sup id,Finset.le_sup (f:=id) (b:=x0) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x1) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x2) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x3) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x4) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x5) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x6) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x7) (by simp [L]),
    Finset.le_sup (f:=id) (b:=x8) (by simp [L]),?_⟩
  refine ne_of_lt ((Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤)).mpr ?_)
  intro x h
  simp only [L,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lt_top_iff_ne_top.mpr (by norm_num)
  · exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (by norm_num))
  · exact lt_top_iff_ne_top.mpr (ENNReal.ofReal_ne_top)
  · exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  · exact lt_top_iff_ne_top.mpr (ENNReal.ofReal_ne_top)
  · exact lt_top_iff_ne_top.mpr (ENNReal.ofReal_ne_top)
  · exact lt_top_iff_ne_top.mpr (box_fee_lt bg h₀ C₀)
  · exact lt_top_iff_ne_top.mpr (ENNReal.ofReal_ne_top)
  · exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))))

lemma edge_v (t : Entry bg h₀ g H) : Fintype.card (Ed t.q) + 1 = Fintype.card H.verts := by
  rw [(size_tree t.tree).1,← Set.fintypeCard_eq_ncard]

variable (f : Quote F ch Mp C₀ a J)
include f

lemma Quote.one : 1 ≤ J := le_trans (by norm_num) f.two

lemma Quote.fixed (t : Entry bg h₀ g H) {m : ℝ≥0∞} (h : m ≤ J) :
    m ≤ J^Fintype.card H.verts := h.trans (le_self_pow₀ f.one t.order_pos.ne')

lemma Quote.edges (t : Entry bg h₀ g H) {m : ℝ≥0∞} (h : m ≤ J) :
    m^Fintype.card (Ed t.q) ≤ J^Fintype.card H.verts :=
  (pow_le_pow_left' h _).trans (pow_le_pow_right₀ f.one (by have := edge_v t; omega))

lemma Quote.full (t : Entry bg h₀ g H) {m : ℝ≥0∞} (h : m^(Gcut bg+1) ≤ J) :
    m^H.edgeSet.ncard ≤ J^Fintype.card H.verts := by
  rcases le_total 1 m with s|s
  · refine (pow_le_pow_right₀ s t.sparsity).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left' h _
  exact (pow_le_one₀ (by simp) s).trans (one_le_pow₀ f.one)

end
end NewtonI.Plain

