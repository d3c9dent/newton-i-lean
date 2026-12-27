import NewtonI.Seed.Threshold

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

variable {t : Pass bg h₀ H} {D₁ : ℝ} {y : J.verts}
open Specification (Route delta extra inverseTree inflate)

def pay (P : Trial A) (bg : Background) (J H : Full A.n) :=
  Pins.retainedCost (P.marked (nu bg)) (tilt P bg J) (P.N^zeta bg) P.eventW H
def factor (P : Trial A) (bg : Background) (err : ℝ) (J : Full A.n) :=
  (2*P.N^Physical.eps bg err) / base P bg J
def amount (P : Trial A) (bg : Background) (err : ℝ) (J H : Full A.n) :=
  factor P bg err J * pay P bg J H
def rent (t : Pass bg h₀ H) :=
  inflate (scaleRange bg h₀) H (Physical.eps bg err) (level t) 0
def coreInv (P : Trial A) (t : Pass bg h₀ H) :=
  inverseTree t.q t.J P.eventW

lemma base_pos (P : Trial A) (bg : Background) (J : Full A.n) : 0 < base P bg J :=
  mul_pos (capFactor_pos ..) (Finset.prod_pos (fun e _ => P.event_pos e))

lemma factor_pos (P : Trial A) (bg : Background) (err : ℝ) (J : Full A.n) :
    0 < factor P bg err J :=
  div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos P.nn _)) (base_pos P bg J)

lemma pay_pos (P : Trial A) (bg : Background) (J H : Full A.n) : 0 < pay P bg J H :=
  mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos P.nn _) (capFactor_pos ..))

lemma rent_pos (t : Pass bg h₀ H) : 0 < rent t :=
  Specification.inflate_pos (by exact_mod_cast t.ξ.val.val.pos) _ _ _ _ _

lemma core_pos (P : Trial A) (t : Pass bg h₀ H) : 0 < coreInv P t :=
  by unfold coreInv Specification.inverseTree;exact Finset.prod_pos fun i _ => inv_pos.mpr (P.event_pos i)

lemma Agrees.slope (u : Agrees P t) :
    tilt P bg (subgraph t) (Pins.rankH (P.marked (nu bg)) H) = P.N^(alpha bg * (level t:ℝ)) := by
  rw [u.rank_eq,tilt,tilt29,subgraph,Nat.cast_add,add_sub_cancel_left]

lemma Agrees.form (u : Agrees P t) :
    amount P bg err (subgraph t) H * (∏ e ∈ omitted t.q, P.eventW e) =
      2 * 40^H.edgeSet.ncard * P.N^Physical.eps bg err * P.N^(alpha bg*(level t:ℝ)) *
        (capFactor (P.N^zeta bg) P.eventW H * (∏ e ∈ omitted t.q, P.eventW e) /
          base P bg (subgraph t)) := by
  unfold amount factor pay Pins.retainedCost Pins.outerWeight
  rw [u.slope]
  ring

theorem Agrees.cancel (u : Agrees P t) (b : PrefixOK P ch C₀) :
    amount P bg err (subgraph t) H * (∏ e ∈ omitted t.q, P.eventW e) ≤ rent t * coreInv P t := by
  let L := Specification.extra t.q t.J
  have z : 0 ≤ zeta bg := by unfold zeta;linarith only [lam_pos bg]
  have r : (∏ j ∈ L, min (P.eventW j) (P.N^zeta bg)) ≤ P.N^(zeta bg*(level t:ℝ)) := by
    refine (Finset.prod_le_prod₀ (s:=L)
      (fun j _ => le_min (P.event_pos j).le (Real.rpow_nonneg P.nn.le _))
      (fun j _ => min_le_right (P.eventW j) (P.N^zeta bg))).trans ?_
    rw [Finset.prod_const,← Real.rpow_mul_natCast P.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le P.one (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_add_right ..) z)
  rw [u.form,u.cancelA b,rent,Specification.inflate_eq (n:=A.n) P.nn,Real.rpow_zero,mul_one,mul_assoc _ _ (coreInv ..)]
  have k : 0 < P.N := P.nn
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r (core_pos P t).le) (by positivity)

theorem Grown.normalized (h : Grown P bg I J) (b : StampBudget ch A.n) :
    1 ≤ factor P bg err J * halfZ P bg h₀ ch.c ch.B J (tilt P bg J) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.half b) (factor_pos ..).le)
  have n := (base_pos P bg J).ne'
  have d := (Real.rpow_pos_of_pos P.nn (Physical.eps bg err)).ne'
  rw [factor,Real.rpow_neg P.nn.le]
  field_simp

end
end NewtonI.Seed

