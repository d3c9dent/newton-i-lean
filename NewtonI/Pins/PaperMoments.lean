import NewtonI.Pins.Estimates

/-! One common threshold for good times and all three clauses of pinmoments. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

open PinLedger
attribute [local instance high] pinLiveEq

theorem Estimates.batch {p : Plan H} {u : PairId A.n → ℝ}
    (est : Estimates R S bg p u)
    {B T : Finset (Live H.coe p.M)}
    (hj : j < Powers.count (Gcut bg)) (ac : (liftGraph T).IsAcyclic)
    (pay : Cut p bg R j B T) (pay' : Cut p bg S j B T)
    (ready : Ready left right none B j (fun e => W R H e.val)
      (fun t => R.N ^ (-pinA bg p.i t)) (fun t => R.N ^ pinB bg p.i t))
    (ready' : Ready left right none B j (fun e => W S H e.val)
      (fun t => S.N ^ (-pinA bg p.i t)) (fun t => S.N ^ pinB bg p.i t))
    (ch : Chords B T (W R H)) (ch' : Chords B T (W S H))
    (x : Live H.coe p.M) (m : x ∈ B \ T) :
    let P := (chordCycle ch x m).erase x.val
    (∀ f ∈ P, f ∉ p.M.edgeSet) ∧
    (∫ t in R.commonSet S, ∑ f ∈ P, |t-clock H u f| *
      R.kernel S (edgeOf R H x.val) (edgeOf R H x.val) t) ≤
      R.N ^ (-3 * pinA bg p.i j / 2) := by
  obtain ⟨p1, sz, sub⟩ := recorded pay ready ch x m
  have p2 := (recorded pay' ready' ch' x m).1
  rw [← cycle_same ac ch ch' x m] at p2
  exact est.chord j hj _ _ p1 p2 sz sub

def AllMoments (bg : Background) {err : ℝ} (herr : 0 < err) (n : ℕ) : Prop :=
  ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
  ∀ R S : Trial A, R.q = qChoice bg err herr → S.q = qChoice bg err herr →
  ∀ {k C₀ d : ℝ}, R.WordData S k C₀ d →
  ∀ (H : (Complete A.n).Subgraph) (p : Plan H), p.Valid bg R → p.Valid bg S →
    R.G.Tests (pinParam bg p.i) → S.G.Tests (pinParam bg p.i) →
    ∀ u, AtTime R bg H p u → AtTime S bg H p u → Estimates R S bg p u

theorem l_pinmoments (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, AllMoments bg herr n := by
  filter_upwards [budget_eventual bg, pinFacts_eventual bg herr] with n num facts
  intro A hn hm R S qr qs k C₀ d w H p v v' tr ts u h h'
  refine estimates w v v' (facts hn hm R qr w.left _ v.1)
    (facts hn hm S qs w.right _ v'.1) tr ts h h' ?_
  have eq : R.N = (n:ℝ) := congrArg Nat.cast hn
  rwa [eq]

theorem times_and_moments (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    let η := pinErr bg err
    let he := pinErr_pos bg herr
    ∃ ch : FixedChoice bg η he,
      1 ≤ diagTime bg Mp ch.B ∧ trackCost bg Mp ch.B + 4 ≤ diagTime bg Mp ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts bg η (diagTime bg Mp ch.B) he ch.B ch.c ch.A₀ CdaggerD n ∧
        TimeFacts bg he ch.c ch.B Mp n ∧ AllMoments bg he n := by
  obtain ⟨ch,o,k,b⟩ := l_goodtimes_list bg herr Mp hCd
  obtain ⟨m,h⟩ := eventually_atTop.1 (l_pinmoments bg (pinErr_pos bg herr))
  refine ⟨{ch with N0 := max ch.N0 m}, o, k, ?_⟩
  intro n hn
  have le : max ch.N0 m ≤ n := hn
  exact ⟨(b n (le_max_left _ _ |>.trans le)).1,
    (b n (le_max_left _ _ |>.trans le)).2, h n (le_max_right _ _ |>.trans le)⟩

end SyncPin
end
end NewtonI.Physical
