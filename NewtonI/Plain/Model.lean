import NewtonI.Plain.Root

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
variable {S : VP.NewtonSolution a bg.T}

structure Model (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a δ : ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) (Q : Trial A)
    (Z : Set (TreeVolume.Config (Ed t.q))) : Prop where
  cal : Calibrated ch Mp C₀ a A.n
  matched : Physical.Matches bg A A.n
  band : Restore.Band bg δ
  stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Installed ch C₀ S A.n)
  price : PriceReady Q ch Mp C₀ (decode t) (moves t) t.q ∅ (tags t) a
  meas : MeasurableSet Z
  live : ∀ z ∈ Z, ∃ P, Picture P ch Mp C₀ C a δ ⊥ (floorAt bg A.n h₀) t d z
  reg : ∃ v : TreeVolume.Times t.q, Region Q ch Mp ⊥ (floorAt bg A.n h₀) t d v

variable (u : Model ch Mp C₀ C a δ t d Q Z)
include u

lemma Model.gains : Gains ch Mp C₀ (decode t) (moves t) t.turn t.x ∅ (tags t) a δ t.tree
    (Tree.laws (fees Q ch a δ t)) := by
  obtain ⟨S,h,⟨i⟩⟩ := u.stage
  exact i.gains u.cal u.matched h (schemeOf (t:=t) u.band) t.away u.price Q

lemma Model.one (h : 0 < (omitted t.q).card) :
    photoLaw Q ch a δ t Z ≤ Coarse.price (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard 1
      (Gcut bg) := by
  refine (u.gains.single (dial t) Z u.meas ?_).2
  intro b z hz
  obtain ⟨P,r⟩ := u.live _ hz
  exact ⟨P,_,r.seen,r.reg.one h⟩

lemma Model.many (h : packK (2*rStar) (fanM bg) ≤ (omitted t.q).card) :
    photoLaw Q ch a δ t Z ≤ Coarse.price (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard rStar
      (Gcut bg) := by
  refine (u.gains.multiple (M₀:=fanM bg) (r:=rStar) (by decide) (dial t) Z u.meas ?_).2
  intro b z hz
  obtain ⟨P,r⟩ := u.live _ hz
  exact ⟨P,_,r.seen,r.reg.many r.fan h⟩

lemma Model.control : LawBounds A bg (priceData A bg ch a) t.q (tags t) (fees Q ch a δ t) := by
  obtain ⟨_,_,b⟩ := u.price.atTime
  exact price_control Q b.toPrefixOK u.matched u.price.back u.band u.cal.room₀ t.q (tags t)

lemma Model.rate (i : Ed t.q) :
    Tree.laws (fees Q ch a δ t) i univ ≤ ENNReal.ofReal (fixedMass ch a) *
      (if i ∈ tags t then power A.n (-(1/2:ℝ)) else 1) := by
  apply (u.control i).mass.trans
  have b := u.matched
  have eq : (priceData A bg ch a).T = bg.T := b.2.1
  unfold massLimit
  split_ifs with l
  · refine le_trans (b:=power A.n (-(1/2:ℝ))) ?_ (le_mul_of_one_le_left' ?_)
    · exact power_le Q.one (by linarith [nu_short bg])
    · exact ENNReal.one_le_ofReal.mpr (le_max_left ..)
  · rw [mul_one,eq]
    exact ENNReal.ofReal_le_ofReal ((le_max_right ..).trans (le_max_right ..))
  · rw [mul_one,eq,Physical.Prefix.profileConst,b.2.1,b.2.2.1]
    exact ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))

lemma Model.no_tax (i : Ed t.q) :
    Tree.laws (fees Q ch a δ t) i univ ≤ ENNReal.ofReal (fixedMass ch a) := by
  refine (u.rate i).trans (mul_le_of_le_one_right' ?_)
  split
  · exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos Q.one (by norm_num))
  exact le_rfl

lemma Model.finite (i : Ed t.q) : IsFiniteMeasure (Tree.laws (fees Q ch a δ t) i) :=
  ⟨lt_of_le_of_lt (u.no_tax i) ENNReal.ofReal_lt_top⟩

lemma Model.plain :
    photoLaw Q ch a δ t Z ≤
      (ENNReal.ofReal (fixedMass ch a) ^ Fintype.card (Ed t.q) *
        power A.n (-(1/2:ℝ)*(slots t).card)) * (boxFee bg h₀ C₀ * power A.n (3*dg bg err/2)) := by
  letI := u.finite
  have h : Z ⊆ univ ×ˢ box bg h₀ C₀ A.n := by
    intro z hz
    obtain ⟨P,r⟩ := u.live _ hz
    exact ⟨mem_univ _,r.root u.cal u.matched⟩
  refine (measure_mono h).trans ?_
  rw [photoLaw,Measure.prod_prod,box_volume,Measure.pi_univ]
  refine mul_le_mul' ((Finset.prod_le_prod (fun i _ => u.rate i)).trans_eq ?_) le_rfl
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.prod_filter,
    Finset.prod_const,power_times]
  rfl

end
end NewtonI.Plain
