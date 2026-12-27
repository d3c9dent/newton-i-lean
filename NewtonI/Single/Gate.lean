import NewtonI.Single.Exclude

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 940000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1350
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

variable {h f : Ed q} {b : H.verts}
variable {mode : Special} {cl : Times q → ℝ}
variable {board : Desk q (o.father h)} {δ : ℝ} {g' : H.verts → RoughPin}
variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
variable (form : Form o h f b)
  (c₀ : Bounds bg h₀ C₀ A.n B D)
  (fit : IndexFit o v z₂ g)
  (run : Played B P x o v z₂ D (pulses B board.tree (o.father h) board.marks g).force
    (legs B board.tree (o.father h) board.marks D z₃ g)
    ((allowance bg A.n)^4) ((lay p l q v t₀).anchor x))

structure Watch (P : Trial A) (bg : Physical.Background) (o : Orientation q)
    (h f : Ed q) (b : H.verts) (mode : Special) (δ : ℝ) (cl : Times q → ℝ)
    (σ : Finset (Ed q)) (v : Times q) (L : Layout H.verts) : Prop where
  marks : Marks P o σ
  special : Spec P h mode δ v
  anchor : L.anchor (o.child h) = cl v
  live : Live P (o.child f) (o.father f)
  point : v f ∉ P.pointBad (physicalEdge P q f) (d2 bg)
  chord : Live P (o.child f) b

variable (a₀ : Watch P bg o h f b mode δ cl board.marks v (lay p l q v t₀))
include form r₁ a₀ in
lemma ordinary : Plain board (o.child f) := by
  refine ⟨form.free.1,?_⟩
  intro m d
  exact free_label r₁ board.tree form a₀.special.at_pin.specified a₀.live _
    (a₀.marks.heavy d.symm)

include r₁ rel c₀ run in
lemma impact_at (hit : Hit P a₁ b₁ t) :
    board.gap B D a₁ b₁ (g,z₃) t ≤ B.C * brush P.N := by
  apply (Played.radii r₁ run rel a₁ b₁ hit.1).2.trans
  have k := hit.2.1.trans ((under P.one).trans (brush_ge P.one))
  have f : 3 ≤ B.C := (absorb P.one
    (rel.big.fixed (by norm_num) (by norm_num)) (by decide)).trans c₀.c
  linarith only [k,mul_le_mul_of_nonneg_right f (brush_pos P.one).le]

include r₁ rel run a₀ fit in
lemma snap (m : Rates P bg) : Snapshot P bg o h mode δ cl use board B D g z₃ := by
  obtain ⟨r,t,a⟩ := slot_value r₁ a₀.special a₀.anchor
  have eq : clocks o g = v := funext fun i => congrArg Prod.fst (fit i)
  refine ⟨m,eq.symm ▸ a₀.special,by rw [eq];exact r,by rw [eq];exact t,?_,
    fun _ _ ht => Played.close r₁ run rel.big _ ht⟩
  rw [eq,fit h]
  exact a

lemma pos_clock {N a t : ℝ} (m : TinyScale N) (ht : 0 ≤ t)
    (u : |t-a| ≤ spanN N) (g : roughDelta N < |a|) : 0 ≤ a := by
  by_contra! n
  rw [abs_of_neg n] at g
  have e := u.trans (show spanN N ≤ roughDelta N from pow_le_of_le_one m.dp.le m.ds (by decide))
  linarith only [le_abs_self (t-a),ht,g,e]

lemma clock_large {N : ℝ} (m : TinyScale N) : delta N ≤ roughDelta N :=
  Real.rpow_le_rpow_of_exponent_le m.ge (by norm_num)

include form r₁ rel c₀ fit run a₀ in
lemma close_gate (base : g (o.father h) = 0) (m : Rates P bg)
    (ok : board.globalAt B D z₃ g)
    (cut : g ∉ early board B D z₃ (o.child f) b (o.child h))
    (speed : floorU A.n ≤ ‖(g (o.child f)).2.2‖) :
    CloseShot bg o h f b mode δ cl use board B D z₃ g := by
  obtain ⟨t,k⟩ := m.witness a₀.chord
  have short : |t - (g (o.child f)).1| ≤ spanN P.N := by
    by_contra! z
    exact cut (Or.inl (Or.inl ⟨ok,t,⟨k.1.1,k.1.2.trans (P.P.duration.trans_eq r₁.time.symm)⟩,
      impact_at r₁ rel c₀ run k,z.le⟩))
  have t₁ : roughDelta P.N < |(g (o.child f)).1 - (g (o.father h)).1| :=
    lt_of_not_ge (fun a => cut (Or.inl (Or.inr a)))
  rw [base,show (0:RoughPin).1 = 0 by rfl,sub_zero] at t₁
  have t₂ : roughDelta P.N < |(g (o.child f)).1 - (g (o.child h)).1| :=
    lt_of_not_ge (fun a => cut (Or.inr a))
  have pos := pos_clock m.big k.1.1 short t₁
  have pv : (g (o.child f)).1 = v f := congrArg Prod.fst (fit f)
  refine ⟨P,snap r₁ rel fit run a₀ m,t,m,form.order P,?_,?_,k,
    short,(clock_large m.big).trans t₂.le,fun _ _ =>
    free_label r₁ board.tree form a₀.special.at_pin.specified a₀.live _,
    row_price r₁.setup.toEquipped r₁.matchA r₁.ready.choice rel.big,speed,?_⟩
  · rw [fit h];exact a₀.special.at_pin
  · rw [pv]
    exact m.pin a₀.live (edge_horizon r₁.scheme.toFrame r₁.ready f) a₀.point (pv ▸ pos)
  rw [fit f]
  have c := (norm_snd_le _).trans (r₁.crossing f)
  change ‖(z₂.1 f).2 - P.P.v (o.child f) (o.father f) (max (v f) 0)‖ ≤ _ at c
  rw [max_eq_left (pv ▸ pos),norm_sub_rev] at c
  exact c

end
end NewtonI.Coarse.Single

