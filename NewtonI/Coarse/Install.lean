import NewtonI.Coarse.Section
import NewtonI.VP.Transport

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

variable {a' : ℝ} {S : VP.NewtonSolution a' bg.T}

structure Installed (ch : FixedChoice bg err h₀) (C₀ : ℝ)
    (S : VP.NewtonSolution a' bg.T) (n : ℕ) where
  fees : Fees ch a' n
  system : Predict.System
  bound : Bounds bg h₀ C₀ n (fees.kit S.haT system) S.field
  fits : Rough.Fits S.toRoughFieldData n
  guess : ∀ {A : Cover.Family}, Physical.Matches bg A n → ∀ P : Trial A,
    P.q = qChoice bg err h₀ → P.Stopped → Guess P (fees.kit S.haT system) bg

theorem install (ch : FixedChoice bg err h₀) (C₀ : ℝ) (S : VP.NewtonSolution a' bg.T) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Installed ch C₀ S n) := by
  have u := up bg
  filter_upwards [fees ch S.ha, (tendsto_natCast_atTop_atTop.eventually
    (Rough.fits S.toRoughFieldData)), Predict.l_hardpredict bg h₀,
    u.eventually_ge_atTop (rangeX bg h₀),
    u.eventually_ge_atTop (ceilingV bg h₀ + Real.sqrt C₀),
    u.eventually_ge_atTop S.field.bound, u.eventually_ge_atTop bg.M]
    with n f r h p c b m
  obtain ⟨U,_,_,g⟩ := h
  exact ⟨⟨f,U,⟨p,c,b,le_rfl,le_rfl,m⟩,r,fun h P => g h P⟩⟩

lemma solution_field (S : VP.NewtonSolution a' bg.T)
    (u : A.D.B = S.base) (v : B.T = bg.T) : Field A B S.field := by
  refine ⟨v.trans (show A.T = bg.T by rw [Cover.Family.T,u];rfl).symm,?_,?_⟩
  · intro t _
    rw [u];rfl
  intro t h
  have b : t ∉ Icc 0 bg.T := fun k => h.not_ge k.1
  funext y
  simp [RoughFieldData.field,RoughFieldData.extend,b]

namespace Installed
variable {n : ℕ}
abbrev kit (i : Installed ch C₀ S n) := i.fees.kit S.haT i.system
variable (i : Installed ch C₀ S A.n)
  (cal : Calibrated ch Mp C₀ a' A.n) (m : Physical.Matches bg A A.n) (hu : A.D.B = S.base)

include cal m hu in
lemma stage : Stage ch Mp C₀ A i.kit S.toRoughFieldData :=
  ⟨cal,m,solution_field S hu rfl,i.fees.certified S.haT i.system i.fits,i.fees.loc.large,
    i.bound,fun P => i.guess m P⟩

include cal m in
lemma pay (Q : Trial A) (b : PrefixOK P ch C₀) (back : P.P.a.a = a')
    (band : Restore.Band bg d) (q : Branch H) (tag : Set (Ed q)) :
    Chargeable i.kit (nu bg) tag (Tree.laws (defaultPrices Q ch a' d q tag)) :=
  i.fees.attach S.haT i.system b m back (price_control Q b m back band cal.room₀ q tag)
end Installed

end
end NewtonI.Coarse

