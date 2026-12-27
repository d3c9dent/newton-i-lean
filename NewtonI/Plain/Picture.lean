import NewtonI.Plain.Account
import NewtonI.Tree.Ordinary
import NewtonI.Coarse.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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

open scoped NewtonI.Descent
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ}
variable (w : Population X E ch Mp C₀ C a)

def dial (t : Entry bg h₀ g H) (b : Ed t.q → RoughPin) :=
  (plainLayout t (observedTimes b)).anchor t.x

structure Picture (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a δ : ℝ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t)
    (z : TreeVolume.Config (Ed t.q)) : Prop where
  us : Stop.Usable P ch C₀ C
  reg : Region P ch Mp D₀ f₀ t d (observedTimes z.1)
  seen : Coarse.Sampled P ch Mp C₀ (decode t) (moves t) t.turn t.x ∅ a δ z.1 z.2
    (dial t z.1) (fun _ => 0)
  fan : Fan.Bound P.w (fanM bg)

abbrev fees (Q : Trial A) (ch : FixedChoice bg err h₀) (a δ : ℝ)
    (t : Entry bg h₀ g H) :=
  defaultPrices Q ch a δ t.q (tags t)

abbrev photoLaw (Q : Trial A) (ch : FixedChoice bg err h₀) (a δ : ℝ)
    (t : Entry bg h₀ g H) :=
  (Measure.pi (Tree.laws (fees Q ch a δ t))).prod (volume : Measure PhasePoint)

def debit (A : Cover.Family) {H : Full A.n} (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (C₀ a δ : ℝ) (t : Entry bg h₀ g H) (m : ℝ≥0∞) :=
  tariff bg t * (ENNReal.ofReal (treePrice bg h₀ C₀ t.q) * (densityLoss A H bg Mp ch.B *
      (expense t.q (office A bg ch a δ) * m)))

include w
lemma Population.picture (cal : Calibrated ch Mp C₀ a A.n) (band : Restore.Band bg δ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t) :
    amount X E ch Mp D₀ f₀ t d ≤ 0 ∨
    ∃ (Q : Trial A) (v : TreeVolume.Times t.q) (Z : Set (TreeVolume.Config (Ed t.q))),
      Region Q ch Mp D₀ f₀ t d v ∧ Stop.Usable Q ch C₀ C ∧
      Coarse.PriceReady Q ch Mp C₀ (decode t) (moves t) t.q ∅ (tags t) a ∧
      MeasurableSet Z ∧ (∀ z ∈ Z, ∃ P, Picture P ch Mp C₀ C a δ D₀ f₀ t d z) ∧
      amount X E ch Mp D₀ f₀ t d ≤ debit A ch Mp C₀ a δ t (photoLaw Q ch a δ t Z) := by
  obtain ⟨T,Z,mt,sub,mz,ae,pay₁,pay₂⟩ := w.core D₀ f₀ t d δ
  have h := w.account t d mt ae
  rcases T.eq_empty_or_nonempty with e|⟨⟨y₀,v₀⟩,hv₀⟩
  · left
    apply h.trans
    simp [e,pay]
  obtain ⟨hy,r⟩ := sub hv₀
  have u := w.prior y₀ hy
  right
  refine ⟨X y₀,v₀,Z,r,u,⟨⟨v₀,_,r.ready u w.tuned⟩,w.back _ hy,
    tag_valid r.script u.toPrefixOK r.dist⟩,mz,?_,h.trans ?_⟩
  · intro z hz
    obtain ⟨⟨y,v⟩,⟨ey,reg⟩,eq⟩ := pay₂ z hz
    have e : v = observedTimes z.1 := congrArg Prod.fst eq
    subst v
    have k := w.prior y ey
    exact ⟨X y,k,reg,⟨reg.ready k w.tuned,reg.centered,w.back _ ey,
      (reg.identity (s:=rad H δ) k w.tuned (y:=observedData z.1 z.2)).mp eq.symm,rfl⟩,w.fan _ ey⟩
  let F := Z.indicator (fun _ => (1:ℝ≥0∞))
  have live : AdmissibleTree ch Mp C₀ (Stop.armPower ch.c) C (decode t) (moves t) (book t d)
      t.turn t.x ∅ (tags t) (fun _ _ => 0) a δ T (fun _ => 1) F
      (fun y => treeSignal (X y) t.q) := by
    intro y v h
    obtain ⟨ey,reg⟩ := sub h
    have k := w.prior y ey
    refine ⟨X y,w.init _ ey,reg.observed k w.tuned band (w.back _ ey) ?_,
      tag_valid reg.script k.toPrefixOK reg.dist,rfl⟩
    intro z hz
    exact le_of_eq (Set.indicator_of_mem (pay₁ (y,v) h _ ((reg.identity k w.tuned).mpr hz))
      (fun _ => (1:ℝ≥0∞))).symm
  have cost := ordinary_volume (schemeOf (t:=t) band) cal.toEquipped w.matched cal.cut cal.speed
    mt measurable_const (measurable_const.indicator mz) r.stamp live
  unfold volumeBound integrate at cost
  have b : integrate (Tree.laws (fees (X y₀) ch a δ t)) F = photoLaw (X y₀) ch a δ t Z :=
    lintegral_indicator_one mz
  apply le_trans (mul_le_mul_right cost _)
  exact le_of_eq (congrArg (debit A ch Mp C₀ a δ t) b)

end
end NewtonI.Plain

