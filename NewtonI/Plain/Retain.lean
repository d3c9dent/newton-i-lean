import NewtonI.Plain.Apply
import CoulombR3.Section3.PlainEncode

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

abbrev floorAt (bg : Background) (n : ℕ) (_ : 0 < err) :=
  fun _ : ℕ => (n:ℝ)^(-4 / (Kstar bg:ℝ))

def bill (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (g : ℕ) (t : Tickets (scaleRange bg h₀) g A.n) :=
  ∑ d : Badge A t.2, invoice P ch Mp ⊥ (floorAt bg A.n h₀) t.2 d

def limitAt (bg : Background) (err : ℝ) (n g : ℕ) :=
  (n:ℝ)^rankThreshold (Kstar bg) (dRank bg err) g / 2

theorem retain (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (hg : g ≤ (ranks bg err h₀).r)
    (eq : P.rankTight (ranks bg err h₀) ch.c ch.B g) :
    ENNReal.ofReal (limitAt bg err A.n g) ≤ ∑ t, bill P ch Mp g t := by
  let I := ranks bg err h₀
  let f := floorAt bg A.n h₀
  have cas : P.Cases I ch.c ch.B (alpha bg) (k1 bg err) ⊥ (plain29 g) f :=
    .inl ⟨g,hg,rfl,eq,rfl,rfl⟩
  obtain ⟨book,pay,rd⟩ := pin_coordinates s.toPrefixOK c m s.groups s.pin cas
  have lower := (pay (fun _ => emptyList P Mp) (fun _ _ _ he => False.elim (Finset.notMem_empty _ he))).1
  let W := Pins.underlying (Good P bg h₀ ch.c ch.B ⊥ f)
  let h (H : Full A.n) := Pins.retainedCost (P.marked (nu bg)) (plain29 g)
    (P.N ^ zeta bg) P.eventW H * (Pins.timeProduct P.eventμ H).real (domain P bg Mp ch.B (book H))
  have lo : limitAt bg err A.n g ≤ ∑ H ∈ W, h H := by
    unfold halfZ at lower
    erw [plain_z29 (P.marked (nu bg)) (P.paperWeight I ch.c ch.B) _ _ hg] at lower
    rw [← show P.rankZ I ch.c ch.B g / 2 = limitAt bg err A.n g from congrArg (· / 2) eq]
    exact lower
  have nn (H : Full A.n) (m : H ∈ W) : 0 ≤ h H := by
    have z := (capFactor_pos (P.N ^ zeta bg) P.eventW H).le
    have v : 0 ≤ plain29 g (Pins.rankH (P.marked (nu bg)) H) := by unfold plain29;split <;> simp
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg v z)) measureReal_nonneg
  apply le_trans (ENNReal.ofReal_le_ofReal lo)
  rw [ENNReal.ofReal_sum_of_nonneg nn,Fintype.sum_sigma]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
    (f:=fun H => charge P ch Mp ⊥ f g H) (fun _ _ _ => bot_le)).trans' ?_
  apply Finset.sum_le_sum
  intro H he
  obtain ⟨l,v,r,_⟩ := rd H he
  exact charge_paid s c he r

end
end NewtonI.Plain

