import NewtonI.Tree.Accounts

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

def AdmissibleTree (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (w : FixedLabels p)
    (o : Orientation q) (x : H.verts) (use tag : Set (Ed q)) (anchors : Times q → H.verts → ℝ)
    (a d : ℝ) (R : Set (Sample A.n × Times q))
    (f : Sample A.n × Times q → ℝ≥0∞) (g : TreeVolume.Config (Ed q) → ℝ≥0∞)
    (U : Sample A.n → Ed q → Signal) :=
  ∀ y v, (y,v) ∈ R → ∃ P : Trial A, P.P.x = y ∧
    Observed P ch Mp C₀ G B p l w o x use v (anchors v) a d (f (y,v)) g ∧
    ValidTag q P use tag ∧ U y = treeSignal P q

def office (A : Cover.Family) (bg : Background) {err : ℝ} {h : 0 < err}
    (ch : FixedChoice bg err h) (a d : ℝ) :=
  bridgePrice (priceData A bg ch a) (capD A) d

abbrev defaultPrices (Q : Trial A) (ch : FixedChoice bg err h₀) (a d : ℝ)
    (q : Branch H) (tag : Set (Ed q)) :=
  planPrice Q bg (priceData A bg ch a) q d tag

theorem ordinary_volume (c : Scheme bg h₀ p q x d) (s : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (cut : 2 ≤ C₀)
    (li : Occupation.Light (qChoice bg err h₀) A.n)
    (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (rep : Records Q bg p w)
    (live : AdmissibleTree ch Mp C₀ G B p l w o x use tag anchors a d R f g U) :
    pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d)
      (defaultPrices Q ch a d q tag) g := by
  refine invest (G:=G) (B:=B) (l:=l) (w:=w) (use:=use) (anchors:=anchors)
    (a:=a) (o:=o) c s m Q.P.size cut li mr mp mg ?_
  intro y v hv
  obtain ⟨P,hy,b,h,e⟩ := live y v hv
  refine ⟨P,hy,b,?_⟩
  rw [e]
  exact fun i => settles c b.toSceneData s m (observe_light li b.ready.toPrefixOK)
    o h (b.slow i) (F:=priceData A bg ch a) b.back rfl rep

def massLimit (A : Cover.Family) (F : PriceData) (q : Branch H)
    (tag : Set (Ed q)) (ν : ℝ) (i : Ed q) :=
  if i ∈ tag then F.N^(-(2/3:ℝ)+15*ν) else if lost q i then
    FreePin.Z 1 (F.R+4) * refCost F.a F.T (F.R+4) else
    constantFee F.R F.T (32*Physical.Prefix.profileConst A) / F.A₀

def roughLimit (A : Cover.Family) (F : PriceData) (q : Branch H)
    (tag : Set (Ed q)) (ν : ℝ) (i : Ed q) :=
  if i ∈ tag then F.N^(13*ν) else if lost q i then FreePin.Z 1 (F.R+4) else
    roughCost F (capD A)

lemma price_control (Q : Trial A) (b : PrefixOK P ch C₀) (m : Matches bg A A.n)
    (back : P.P.a.a = a) (kd : Restore.Band bg d) (t : SlowRoom bg a A.n)
    (q : Branch H) (tag : Set (Ed q)) (i : Ed q) :
    let F := priceData A bg ch a
    Control a A.T (ceilingR F)
      (massLimit A F q tag (nu bg) i) (roughLimit A F q tag (nu bg) i)
      (laws (defaultPrices Q ch a d q tag) i) := by
  let F := priceData A bg ch a
  have sh : F.Sound := by rw [show F = priceData A bg ch P.P.a.a by rw [back]]; exact Trial_price_sound b m
  dsimp only [massLimit,roughLimit,laws,pinLaw,defaultPrices,planPrice]
  by_cases eg : i ∈ tag
  · rw [ite_eq_left eg,ite_eq_left eg,ite_eq_left eg]
    exact control_tag b m sh.back (ceilingR_one sh) t
  rw [ite_eq_right eg,ite_eq_right eg,ite_eq_right eg]
  dsimp only [ordinaryPrice]
  by_cases h : lost q i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact (bridge_control sh kd).weaken (zero_lt_one.trans_le (ceilingR_one sh))
      (add_le_add le_rfl (show 4 ≤ A.b^2 by nlinarith [A.large])) le_rfl le_rfl
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  exact physical_rough sh rfl Q (physicalEdge Q q i)

end
end NewtonI.Tree
