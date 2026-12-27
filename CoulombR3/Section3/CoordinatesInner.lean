import CoulombR3.Section3.CoordinatesPlan
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g h : ℝ} {z : ℕ} {W : CoordPowers z}


variable {π : Plan H.verts}
  (u : Ladder T L R F B U p₁ p A M v k S t W a₀ b₀ g δ)
  (om : Omitted H R π g z)
  (conv : Convention L F π S)
  (lft : Ledger L R π (rates B A a₀ b₀ H F T.size T.l.one k))
  (rgt : Ledger L R π (rates B A a₀ b₀ H F T.size T.r.one k))
  (left : Chosen B p H π T.size T.l.one) (right : Chosen B p H π T.size T.r.one)
  (ref : L.Bound T.ha (T.ref R) ((n:ℝ)^(100*((W.G:ℝ)+1)*(W.ε+W.ν'))))
include u om conv lft rgt ref

lemma inner :
    Ordered T H.verts L (edges R ∪ covered π.inside)
      (cap W π.outside.length n) (π.inside.length*δ) := by
  obtain ⟨d,o⟩ := u.rooted
  have a : Ordered T H.verts L (edges R ∪ ∅) (1 * cap W π.count n) 0 := by
    rw [Finset.union_empty,one_mul]
    refine ⟨ref.mono (u.bands.initial _),?_⟩
    rw [neg_zero,Real.exp_zero]
    exact (T.ref_det o u.fit).ge
  have dis := om.reg.mono_right π.right
  simpa using u.reinsert lft.inner rgt.inner om.len conv.inside conv.inTime
    (π.right.trans om.sub) ((Nat.cast_le.mpr (Finset.card_le_card π.right)).trans om.size)
    (by simpa using dis) le_rfl (by norm_num) a

include left right

lemma with_extra (h : 0 < z) (dd : 0 < δ) :
    Ordered T H.verts L (edges R ∪ π.core)
      (2 * cap W π.outside.length n) (δ+π.inside.length*δ) := by
  have a := inner u om conv lft rgt ref
  have b : π.outside.length ≤ z := le_trans (Nat.le_add_right ..) om.len
  have pos := u.bands.cap_nn π.outside.length
  have two : cap W π.outside.length n ≤ 2*cap W π.outside.length n := by linarith
  unfold Plan.core
  cases m : π.middle with
  | none =>
    simpa using a.mono two (le_add_of_nonneg_left dd.le)
  | some e =>
    have n : e ∉ edges R := fun he => Finset.disjoint_left.mp om.reg he (π.mid m)
    have no : e ∉ edges R ∪ covered π.inside :=
      fun he => (Finset.mem_union.mp he).elim n (om.pre e m)
    have cost := u.bands.prescribed _ pos (two.trans (u.bands.top _ b))
    rw [Option.toFinset_some, Finset.union_left_comm]
    exact prescribed (u.estimates 0 h) (om.sub (π.mid m)) (left _ m) (right _ m) a u.fit no cost

theorem respbefore (h : 0 < z) (dd : 0 < δ) :
    Ordered T H.verts L (edges R ∪ π.omitted) ((n:ℝ)^(p.chi/1000)) (((z:ℝ)+1)*δ) := by
  have a := with_extra u om conv lft rgt left right ref h dd
  have b : π.outside.length ≤ z := le_trans (Nat.le_add_right ..) om.len
  have q := u.reinsert lft.outer rgt.outer b conv.outside conv.outTime
    (π.left.trans om.sub) ((Nat.cast_le.mpr (Finset.card_le_card π.left)).trans om.size)
    om.reg (by norm_num) le_rfl a
  refine q.mono (u.bands.top 0 (Nat.zero_le _)) ?_
  have hh : (π.outside.length:ℝ) + π.inside.length ≤ z := by
    exact_mod_cast (show π.outside.length + π.inside.length ≤ z from om.len)
  linarith only [mul_le_mul_of_nonneg_right hh dd.le]

end
end CoulombR3.Section3.Coordinates
