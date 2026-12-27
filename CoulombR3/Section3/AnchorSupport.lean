import CoulombR3.Section3.AnchorScale
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)

variable (tab : Pins.Timetable P B U r.base A d bM)
  (li : Licensed r U P B A) (ok : Scale r B A P)
  (fund : Frame.Funds r B U bM l n) (bm : 0 ≤ bM) (card : Fintype.card a.J.verts ≤ l)
  (band : ¬h.slow → t₀ (name e) ∈ Pins.centralBand B U e bM)
  (level : e.initialScale ≤ M)

def size (r : Coordinates.Range) (B : ExtendedBackground) := sizeR r B + 1
def widthSlow (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (N : ℝ) := (width r B U + 2) * slowScale N r.p.nu
def mark := decide h.slow

lemma primary_le (r : Coordinates.Range) (p : 1 ≤ N) : primary N ≤ slowScale N r.p.nu :=
  Real.rpow_le_rpow_of_exponent_le p (by linarith [r.p.hnu_pos,mu₁_small])

include vc panel l₀ att fund
lemma in_size (ht : t ∈ Icc 0 P.t₁) (init : ‖z-history P t e.left‖ ≤ primary n) :
    ‖z‖ ≤ size r B := by
  have b := (norm_fst_le _).trans (h.history_bound vc panel l₀ att ht)
  rw [size,add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add (init.trans fund.small) b)

lemma in_slow (profile : U.fits e G₁) (sl : h.slow)
    (init : ‖x-recorded P e.left e.right 0‖ ≤ primary n) :
    x ∈ rangeBox (size r B) (widthSlow r B U n) := by
  have hz : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,(l₀.realizes vc).physical_copy.nn⟩
  have m := (h.slow_iff vc l₀ att).mp sl
  rw [(l₀.realizes vc).physical_copy.size] at m
  have y := (h.relative_bound vc panel l₀ att profile hz).trans
    (mul_le_mul_of_nonneg_left m (width_pos ..).le)
  let z₃ := recorded P e.left e.right 0
  have b : ‖x.1-z₃.1‖ ≤ primary n := (norm_fst_le _).trans init
  have c : ‖x.2-z₃.2‖ ≤ primary n := (norm_snd_le _).trans init
  refine ⟨h.in_size vc panel l₀ att fund hz b,?_⟩
  rw [widthSlow,add_mul]
  refine (norm_le_norm_sub_add _ (z₃.2-z₃.1)).trans ?_
  rw [sub_sub_sub_comm,add_comm]
  exact add_le_add y ((norm_sub_le ..).trans ((add_le_add c b).trans (by
    linarith [primary_le r fund.pn])))

def bill (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) (L : RoughSpatialField)
    (l : ℕ) (M : ℝ) (test : Input h.slot → ℝ≥0∞) (mt : Measurable test) :=
  if h.slow then
    (h.model B U L true test mt).slowBill (size r B) (widthSlow r B U n)
      (Frame.budget r B U bM l true n) (primary n)
  else Model.fastBill h.toFrame (h.model B U L false test mt) (size r B) (width r B U*M)
    (Frame.budget r B U bM l false n) (primary n)

omit vc panel l₀ att fund in
lemma bill_m : Measurable (h.bill B U bM L l M test mt) := by
  unfold bill; split;exact Model.slowBill_m _;exact Model.fastBill_m _ _
end Mount

end
end CoulombR3.Section3.Anchor
