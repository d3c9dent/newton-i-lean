import NewtonI.Tree.Options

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
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}
open NewtonI.Descent
variable {q₀ p₀ δ N m M : ℝ}
variable {opt : Special}

/-- §6.6 with the whole normalized time measure on the designated edge,
including the depth law before multiplication by the retained weight. -/
theorem p_vol_alternative (c : Scheme bg h₀ p q x d) (s : Calibrated ch Mp C₀ a A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (ne : R.Nonempty)
    (live : AlternateTree ch Mp C₀ G B p l w o x use tag anchors a d R f g i opt U) :
    ∃ Q : Trial A, Records Q bg p w ∧
      LawBounds A bg (priceData A bg ch a) q tag (defaultPrices Q ch a d q tag) ∧
      laws (swapPrice Q ch a d q tag i opt) i univ ≤ ENNReal.ofReal (opt.cost A bg a (df bg err)) ∧
      (∀ e, e ≠ i → laws (swapPrice Q ch a d q tag i opt) e =
        laws (defaultPrices Q ch a d q tag) e) ∧
      pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d)
        (swapPrice Q ch a d q tag i opt) g := by
  obtain ⟨⟨y,v⟩,r⟩ := ne
  obtain ⟨Q,_,b,_,h,_⟩ := live y v r
  refine ⟨Q,b.records,price_control Q b.ready.toPrefixOK m b.back c.band s.room₀ q tag,?_,?_,
    alternative_volume c s m mr mp mg b.records live⟩
  · simp only [laws,pinLaw,swapPrice,ite_true]
    exact special_mass h (b.back ▸ Q.P.a.back) bg
  intro e he
  simp only [laws,pinLaw,swapPrice,ite_eq_right he]

/-- The two right-hand law choices and their bounds. -/
inductive Tariffs (ch : FixedChoice bg err h₀) (a d : ℝ)
    (p : PinLedger.Plan H) (w : FixedLabels p) (q : Branch H) (tag : Set (Ed q)) :
    Option (Ed q × Special) → (Ed q → Price) → Prop
| standard (Q : Trial A) (rep : Records Q bg p w)
    (control : LawBounds A bg (priceData A bg ch a) q tag (defaultPrices Q ch a d q tag)) :
    Tariffs ch a d p w q tag none (defaultPrices Q ch a d q tag)
| modified (Q : Trial A) (rep : Records Q bg p w) (i : Ed q) (opt : Special)
    (control : LawBounds A bg (priceData A bg ch a) q tag (defaultPrices Q ch a d q tag))
    (mass : laws (swapPrice Q ch a d q tag i opt) i univ ≤ ENNReal.ofReal (opt.cost A bg a (df bg err)))
    (same : ∀ e, e ≠ i → laws (swapPrice Q ch a d q tag i opt) e =
        laws (defaultPrices Q ch a d q tag) e) :
    Tariffs ch a d p w q tag (some (i,opt)) (swapPrice Q ch a d q tag i opt)

/-- Newton-I, eq:vol. Orientation, tag choices, anchors and restrictions are
fixed before integration. Each restoration incurs the surcharge once. -/
theorem p_vol (c : Scheme bg h₀ p q x d) (s : Calibrated ch Mp C₀ a A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (variant : Option (Ed q × Special))
    (live : match variant with
     | none => AdmissibleTree ch Mp C₀ G B p l w o x use tag anchors a d R f g U
     | some (i,op) => AlternateTree ch Mp C₀ G B p l w o x use tag anchors a d R f g i op U) :
    R = ∅ ∧ pay (A:=A) U R f = 0 ∨
    ∃ π, Tariffs ch a d p w q tag variant π ∧
      pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d) π g := by
  rcases R.eq_empty_or_nonempty with h|h
  · exact Or.inl ⟨h,h ▸ pay_empty U f⟩
  right
  match variant with
  | none =>
    obtain ⟨Q,a₀,b,z⟩ := p_vol_ordinary (o:=o) (use:=use) (tag:=tag) (anchors:=anchors)
      (l:=l) (w:=w) (G:=G) (B:=B) (U:=U) c s m mr mp mg h live
    exact ⟨_,.standard Q a₀ b,z⟩
  | some (i,op) =>
    obtain ⟨Q,a₀,b,k,c₀,z⟩ := p_vol_alternative (o:=o) (use:=use) (tag:=tag) (anchors:=anchors)
      (l:=l) (w:=w) (G:=G) (B:=B) (U:=U) (i:=i) (opt:=op) c s m mr mp mg h live
    exact ⟨_,.modified Q a₀ i op b k c₀,z⟩

end
end NewtonI.Tree
