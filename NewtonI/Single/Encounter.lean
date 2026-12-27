import NewtonI.Single.Slide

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

variable {u₁ : R3} {τ : ℝ}
abbrev tol (N : ℝ) := N^(-(9:ℝ)/1000)

structure Encounter (P : Trial A) (bg : Physical.Background) (e : Edge A.n)
    (i j l : Fin A.n) (s a t : ℝ) (v : R3) : Prop where
  rate : Rates P bg
  sides : Sides e i j
  pin : PinAt P e a
  f : Hit P l i s
  g : Hit P l j t
  short : |t-s| ≤ spanN P.N
  away : delta P.N ≤ |s-a|
  free : ∀ k, l ≠ k → ¬Hard P l k
  cost : RowPrice P
  large : floorU P.N ≤ ‖v‖
  paid : ‖P.P.v l i s-v‖ ≤ 2*slip P.N

namespace Encounter
variable (enc : Encounter P bg e i i₀ i₁ s a t u₁)
include enc

lemma rate_Q : Bill P.N (P.G.Q e) (-(96:ℝ)/10000) :=
  pair_rate enc.rate enc.pin enc.sides enc.f enc.g enc.short enc.away

lemma scaled : Bill P.N ‖P.P.v i₁ i s-u₁‖ (-(9:ℝ)/1000) :=
  (((scalar enc.rate.big (a:=2) (by norm_num) (by norm_num)).mul
    (mono enc.rate.big (-(1:ℝ)/8))).cut (norm_nonneg _) enc.paid).up (by norm_num [fee])

lemma drift (m : τ ∈ uIcc s t) : Bill P.N ‖P.P.v i₁ i₀ τ-u₁‖ (-(9:ℝ)/1000) := by
  have z := enc.rate
  have r := uIcc_subset_Icc enc.f.1 enc.g.1 m
  have d := (abs_sub_left_of_mem_uIcc m).trans enc.short
  have a := z.increment i₁ enc.f.1 r d (fun _ => z.lone i₁ enc.cost enc.free)
  have b := z.increment i enc.f.1 r d (fun _ => z.member enc.pin.specified enc.sides enc.rate_Q)
  have p := norm_minus z.big a b
  have h := (scalar z.big (a:=3) (by norm_num) (by norm_num)).mul (z.c.pow 2)
  have e' := (h.mul enc.rate_Q).cut (norm_nonneg _)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (z.span enc.pin.specified r))
  have e₀ : ‖P.P.V i τ-P.P.V i₀ τ‖ = ‖P.P.v e.l e.r τ‖ := by
    change _ = ‖P.P.V e.l τ-P.P.V e.r τ‖
    rcases enc.sides with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
    exact norm_sub_rev ..
  rw [←e₀] at e'
  have f := ((scalar z.big (a:=2) (by norm_num) (by norm_num)).mul
    (mono z.big (-(1:ℝ)/8))).cut (norm_nonneg _) enc.paid
  have result := (p.norm_add z.big le_rfl e').norm_add z.big le_rfl f
  rw [show P.P.V i₁ τ-P.P.V i₁ s-(P.P.V i τ-P.P.V i s)+(P.P.V i τ-P.P.V i₀ τ)+
      (P.P.v i₁ i s-u₁) = P.P.v i₁ i₀ τ-u₁ by
      change _ + (P.P.V i₁ s-P.P.V i s-u₁) = P.P.V i₁ τ-P.P.V i₀ τ-u₁; abel] at result
  exact result.up (by norm_num [fee])

lemma start_pin : ‖P.P.X i₁ s-P.P.X i s‖ ≤ pinR P.N :=
  enc.f.tight enc.rate enc.large enc.scaled
lemma end_pin : ‖P.P.X i₁ t-P.P.X i₀ t‖ ≤ pinR P.N :=
  enc.g.tight enc.rate enc.large (enc.drift right_mem_uIcc)

lemma tube : ‖P.P.X i s-P.P.X i₀ s + (t-s) • u₁‖ ≤
    2*pinR P.N + tol P.N*|t-s| := by
  have h : ‖∫ r in s..t, P.P.v i₁ i₀ r-u₁‖ ≤ tol P.N*|t-s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun _ h => (enc.drift (uIoc_subset_uIcc h)).le)
  rw [intervalIntegral.integral_sub
    ((P.P.cv i₁ i₀).mono (uIcc_subset_Icc enc.f.1 enc.g.1)).intervalIntegrable
    intervalIntegrable_const,intervalIntegral.integral_const,←move_X P _ _ enc.f.1 enc.g.1] at h
  let X := P.P.X
  have a := (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add enc.end_pin enc.start_pin)) h)
  rw [show (X i₁ t-X i₀ t-(X i₁ s-X i s))-(P.P.y i₁ i₀ t-P.P.y i₁ i₀ s-(t-s) • u₁) =
      P.P.X i s-P.P.X i₀ s+(t-s) • u₁ by
      change _ - (X i₁ t-X i₀ t-(X i₁ s-X i₀ s)-(t-s) • u₁) = X i s-X i₀ s+(t-s) • u₁
      abel,←two_mul] at a
  exact a

end Encounter

end
end NewtonI.Coarse.Single

