import NewtonI.Singles.Snap

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
abbrev feesAt (Q : Trial A) (ch : FixedChoice bg err h₀) (a δ : ℝ) (t : Entry bg h₀ g H)
    (h : Ed t.q) (u : Levels A.n) :=
  swapPrice Q ch a δ t.q (tags t) h (mode u)

abbrev lawAt (Q : Trial A) (ch : FixedChoice bg err h₀) (a δ : ℝ) (t : Entry bg h₀ g H)
    (h : Ed t.q) (u : Levels A.n) :=
  (Measure.pi (Tree.laws (feesAt Q ch a δ t h u))).prod (volume : Measure PhasePoint)

structure Plate (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a δ : ℝ) (t : Entry bg h₀ g H)
    (d : Badge A t) (h : Ed t.q) (u : Levels A.n) (Q : Trial A)
    (Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))) : Prop where
  cal : Calibrated ch Mp C₀ a A.n
  matched : Physical.Matches bg A A.n
  band : Restore.Band bg δ
  stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Coarse.Installed ch C₀ S A.n)
  flags : ∀ r, MeasurableSet (Z r)
  scene : ∀ r, ∀ z ∈ Z r, ∃ P, Snap P ch Mp C₀ C a δ t d h u r z
  records : Records Q bg (decode t) (book t d)
  ready : Coarse.PriceReady Q ch Mp C₀ (decode t) (moves t) t.q ∅ (tags t) a
  control : LawBounds A bg (priceData A bg ch a) t.q (tags t) (fees Q ch a δ t)
  price : Tree.laws (feesAt Q ch a δ t h u) h univ ≤ ENNReal.ofReal ((mode u).cost A bg a (df bg err))
  same : ∀ j : Ed t.q, j ≠ h →
    Tree.laws (feesAt Q ch a δ t h u) j = Tree.laws (fees Q ch a δ t) j

lemma develop (w : Venue X E ch Mp C₀ C a) (band : Restore.Band bg δ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :
    total X E ch Mp t d h u ≤ 0 ∨
    ∃ Q Z, Plate ch Mp C₀ C a δ t d h u Q Z ∧
      total X E ch Mp t d h u ≤ premium bg err u g *
        debit A ch Mp C₀ a δ t (lawAt Q ch a δ t h u (⋃ i, Z i)) := by
  obtain ⟨T,Z,mt,sub,mz,ae,pay₁,pay₂⟩ := core w.toPopulation t d h u δ
  have b := account w.toPopulation t d h u mt ae
  rcases T.eq_empty_or_nonempty with e|ne
  · left
    apply b.trans
    simp [e,pay]
  let F := (⋃ i, Z i).indicator (fun _ => (1:ℝ≥0∞))
  have ms : MeasurableSet (⋃ i, Z i) := MeasurableSet.iUnion mz
  have live : AlternateTree ch Mp C₀ (Stop.armPower ch.c) C (decode t) (moves t) (book t d)
      (fromPin t h) t.x ∅ (tags t) (fun _ _ => 0) a δ T (fun _ => 1) F
      h (mode u) (fun y => clocks (X y) t.q h u) := by
    intro y v hv
    obtain ⟨r,ey,⟨reg,inside,check⟩,_⟩ := mem_iUnion.mp (sub hv)
    have k := w.prior y ey
    refine ⟨X y,w.init _ ey,observed (fromPin t h) reg k w.tuned band (w.back _ ey) ?_,
      tag_valid reg.script k.toPrefixOK reg.dist,gate_signal k.stop check inside,?_⟩
    · intro z hz
      exact le_of_eq (Set.indicator_of_mem (pay₁ (y,v) hv _ ((identifies _ reg k w.tuned).mpr hz))
        (fun _ => (1:ℝ≥0∞))).symm
    · intro j hj
      simp only [clocks,hj,ite_false]
  obtain ⟨⟨y₀,v₀⟩,hy⟩ := ne
  obtain ⟨_,ey₀,z,_⟩ := mem_iUnion.mp (sub hy)
  let Q := X y₀
  have k₀ := w.prior y₀ ey₀
  have rep := z.toRegion
  have back := w.back y₀ ey₀
  have ready := rep.ready k₀ w.tuned
  have ctl := price_control Q k₀.toPrefixOK w.matched back band w.cal.room₀ t.q (tags t)
  have cost := alternative_volume (schemeOf (t:=t) band) w.cal w.matched mt measurable_const
    (measurable_const.indicator ms) rep.stamp live
  refine .inr ⟨Q,Z,⟨w.cal,w.matched,band,w.stage,mz,?_,rep.stamp,
    ⟨⟨v₀,_,ready⟩,back,tag_valid rep.script k₀.toPrefixOK rep.dist⟩,ctl,?_,?_⟩,?_⟩
  · intro r z hz
    obtain ⟨⟨y,v⟩,⟨ey,reg⟩,eq⟩ := pay₂ r z hz
    have e : v = observedTimes z.1 := congrArg Prod.fst eq
    subst v
    have k := w.prior y ey
    exact ⟨X y,k,reg,⟨reg.1.ready k w.tuned,reg.1.centered,w.back _ ey,
      (identifies (fromPin t h) reg.1.toRegion (s:=rad H δ) k w.tuned
        (y:=observedData z.1 z.2)).mp eq.symm,rfl⟩⟩
  · simp only [Tree.laws,pinLaw,feesAt,swapPrice,ite_true,eq_self]
    exact special_mass (gate_signal k₀.stop z.check z.inside) (back ▸ Q.P.a.back) bg
  · intro j hj
    simp only [Tree.laws,feesAt,Plain.fees,pinLaw,swapPrice,hj,ite_false]
  · have e : integrate (Tree.laws (feesAt Q ch a δ t h u)) F =
        lawAt Q ch a δ t h u (⋃ i, Z i) := lintegral_indicator_one ms
    apply b.trans
    apply (mul_le_mul_right cost _).trans
    rw [mul_assoc]
    exact le_of_eq (congrArg (fun z => premium bg err u g * debit A ch Mp C₀ a δ t z) e)

end
end NewtonI.Singles

