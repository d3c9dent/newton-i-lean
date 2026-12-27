import NewtonI.Tree.Ordinary

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}

structure Calibrated (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) (n : ℕ) : Prop
    extends Restore.Equipped bg ch Mp C₀ n where
  speed : Occupation.Light (qChoice bg err h₀) n
  room₀ : SlowRoom bg a n
  cut : 2 ≤ C₀

lemma calibrated (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀) (a : ℝ) :
    ∃ ch : FixedChoice bg (Restore.chosenError bg err) (Restore.chosen_pos bg he),
      ∀ n ≥ ch.N0, Calibrated ch Mp C₀ a n := by
  obtain ⟨ch,s⟩ := Restore.equip bg he Mp hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop ch.N0).and
    ((Occupation.light_eventual _ ch.hFits).and (slow_room bg a)))
  refine ⟨{ch with N0:=N}, fun n hn => ⟨?_,(hN n hn).2.1,(hN n hn).2.2,hc⟩⟩
  obtain ⟨b,v,t⟩ := s n (hN n hn).1
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := b
  exact ⟨⟨a,b,c,d,e,f,g,i,j⟩,v,t⟩

def LawBounds (A : Cover.Family) (bg : Background) (F : PriceData) {H : Full A.n} (q : Branch H)
    (tag : Set (Ed q)) (π : Ed q → Price) :=
  ∀ i, Control F.a F.T (ceilingR F) (massLimit A F q tag (nu bg) i)
    (roughLimit A F q tag (nu bg) i) (laws π i)

/-- §6.6, all ordinary time laws. The chart and the resulting laws are chosen once for
the entire restriction, before integrating against the independent initial sample. -/
theorem p_vol_ordinary (c : Scheme bg h₀ p q x d) (s : Calibrated ch Mp C₀ a A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (ne : R.Nonempty)
    (live : AdmissibleTree ch Mp C₀ G B p l w o x use tag anchors a d R f g U) :
    ∃ Q : Trial A, Records Q bg p w ∧
      LawBounds A bg (priceData A bg ch a) q tag (defaultPrices Q ch a d q tag) ∧
      pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d)
        (defaultPrices Q ch a d q tag) g := by
  obtain ⟨⟨y,v⟩,r⟩ := ne
  obtain ⟨Q,_,b,_⟩ := live y v r
  exact ⟨Q,b.records,price_control Q b.ready.toPrefixOK m b.back c.band s.room₀ q tag,
    ordinary_volume c s.toEquipped m s.cut s.speed mr mp mg b.records live⟩

lemma pay_empty (U : Sample A.n → Ed q → Signal) (f : Sample A.n × Times q → ℝ≥0∞) :
    pay (A:=A) U ∅ f = 0 := by simp [pay]

theorem ordinary_fixed (c : Scheme bg h₀ p q x d) (s : Calibrated ch Mp C₀ a A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (live : AdmissibleTree ch Mp C₀ G B p l w o x use tag anchors a d R f g U) :
    pay (A:=A) U R f = 0 ∨
    ∃ Q : Trial A, Records Q bg p w ∧
      LawBounds A bg (priceData A bg ch a) q tag (defaultPrices Q ch a d q tag) ∧
      pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d)
        (defaultPrices Q ch a d q tag) g := by
  rcases R.eq_empty_or_nonempty with h|h
  · exact Or.inl (h ▸ pay_empty U f)
  exact Or.inr (p_vol_ordinary c s m mr mp mg h live)

end
end NewtonI.Tree
