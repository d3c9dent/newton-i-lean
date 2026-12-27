import NewtonI.Single.Rates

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


lemma q_lower (P : Trial A) (e : Edge A.n) : A.S ≤ P.G.Q e :=
  A.scale.le.trans ((P.G.path e).scale_lower _ (P.G.path e).zero)

namespace Rates
variable (m : Rates P bg)
include m

lemma scale : Bill P.N A.S (-(1:ℝ)/3) :=
  ⟨A.D.hs.le,A.scale.le,P.one⟩
lemma bk : Bill P.N A.b fee := m.c.cut A.bp.le (NewtonI.Tree.b_le _)

lemma span (s : Specified P e) (h : t ∈ P.P.J) :
    ‖P.P.y e.l e.r t‖ + ‖P.P.v e.l e.r t‖ ≤ 3*P.C^2*P.G.Q e := by
  have hi : P.G.isolated P.L e := s.elim (P.binary_isolated m.stop) (fun a => a.1.1.1)
  have g := P.uniform m.stop hi
  have hc := P.unit_C
  have hp := P.pos_C
  have hq := P.G.QQ e
  have ht₁ := Slow.dist_unit (Slow.unit P h) (Slow.unit P (P.G.nearest e))
  have hr : (P.G.path e).r (P.G.τ e) ≤ P.C*P.G.Q e :=
    (g.minimal 0 P.P.zero).trans g.initial
  have hr' : P.G.Q e * |t - P.G.τ e| ≤ P.C*P.G.Q e :=
    (mul_le_of_le_one_right hq.le ht₁).trans (le_mul_of_one_le_left hq.le hc)
  have h₁ : ‖P.P.y e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e+P.C*P.G.Q e) :=
    (g.radial t h).trans (mul_le_mul_of_nonneg_left (add_le_add hr hr') hp.le)
  have h₂ : ‖P.P.v e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e) :=
    (speed_scale m.stop m.size m.light e h).trans (mul_le_mul_of_nonneg_left (g.high _ h) hp.le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma errors (h : Specified P e) : P.P.Controlled e.l e.r P.ε :=
  h.elim (P.binary_errors m.stop) (fun a => P.high_errors m.stop a.1)

lemma tiny_lower (h : P.P.tiny e) (ht : t ∈ P.P.J) :
    P.G.Q e * delta P.N ≤ P.N^(24*fee)*‖P.P.y e.l e.r t‖ := by
  have h0 : delta P.N ≤ 1 := (mono m.big _).unit (by norm_num : (-(1:ℝ)/100)≤0)
  have h₁ := ((P.tracked m.stop h).1 t ht).1
  have h₂ : A.S ≤ ‖P.P.y e.l e.r t‖*A.b^20 := by
    change _ < ‖P.P.y e.l e.r t‖*A.b^20 at h₁
    linarith only [h₁,show 0 < A.S from A.D.hs]
  refine ((mul_le_of_le_one_right (P.G.QQ _).le h0).trans (P.binary_Q h)).trans
    ((mul_le_mul_of_nonneg_right h₂ A.bp.le).trans ?_)
  rw [mul_assoc,mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_right (((m.bk.pow 20).mul m.bk).bound
    (by norm_num [fee])) (norm_nonneg _)

lemma depth_lower (h : P.deep e) (hs : s ∈ P.traverse m.stop h)
    (ht : t ∈ P.P.J) (away : delta P.N ≤ |t-s|) :
    P.G.Q e * delta P.N ≤ P.N^(24*fee)*‖P.P.y e.l e.r t‖ := by
  let g := P.uniform m.stop h.1.1
  have k := P.traverse_span m.stop h
  have d : |t-s| ≤ |t-P.G.τ e| + 241*P.G.h e := by
    apply (abs_sub_le _ (P.G.τ e) _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith only [k,hs.1]
  have hd : P.G.Q e * (241*P.G.h e) = 241 * P.G.p e := by
    rw [Local.Edges.h,mul_left_comm,mul_div_cancel₀ _ (P.G.QQ e).ne']
  apply (mul_le_mul_of_nonneg_left (away.trans d) (P.G.QQ e).le).trans
  rw [mul_add,hd]
  refine (add_le_add (g.linear _ ht) (mul_le_mul_of_nonneg_left (g.minimal _ ht)
    (by norm_num : (0:ℝ)≤241))).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right ((m.c.add m.big
    (scalar m.big (a:=241) (by norm_num) (by norm_num))).bound (by norm_num [fee])) (norm_nonneg _)
end Rates

end
end NewtonI.Coarse.Single
