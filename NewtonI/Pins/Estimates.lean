import NewtonI.Pins.Feed

/-! Deterministic Newtonian moment bounds, for one common graph and
one deletion stage. The clocks on its two copies need not agree. -/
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
variable {p : Plan H} {u : PairId A.n → ℝ}

abbrev mass (R S : Trial A) (l : PairId A.n) :=
  ∫ x in R.commonSet S, R.kernel S (R.label l) (R.label l) x

def ForestEstimate (R S : Trial A) (bg : Background) (p : Plan H)
    (u : PairId A.n → ℝ) : Prop :=
  ∀ e ∈ p.U.edgeSet, e ∉ p.M.edgeSet →
    let l := edgeOf R H e
    let τ := clock H u e
    (R.G.angle (pinParam bg p.i) l ↔ S.G.angle (pinParam bg p.i) l) →
      (¬ R.G.angle (pinParam bg p.i) l →
        (∫ x in R.commonSet S, |x-τ| * R.kernel S l l x) ≤ R.N ^ (-(pinParam bg p.i).chi/2)) ∧
      (R.G.angle (pinParam bg p.i) l → R.MatchedBounds S bg p.i l τ)

def RemovedEstimate (R S : Trial A) (bg : Background) (i j : ℕ) : Prop :=
  ∀ l : PairId A.n,
    (R.eventW l ≤ R.N ^ (-pinA bg i j) → S.eventW l ≤ S.N ^ (-pinA bg i j) →
      mass R S l ≤ 8 * Real.log R.N * R.N ^ (-pinA bg i j)) ∧
    (R.eventW l ≤ R.N ^ pinB bg i j → S.eventW l ≤ S.N ^ pinB bg i j →
      mass R S l ≤ 8 * Real.log R.N * R.N ^ pinB bg i j ∧
      R.m₀ S l ≤ R.N ^ (-R.L.chi / 5)) ∧
    (∀ a : ℝ, R.G.star (R.label l) ≤ R.N ^ (-a/2) →
      S.G.star (S.label l) ≤ S.N ^ (-a/2) → mass R S l ≤ 8 * R.N ^ (-a/2))

def ChordEstimate (R S : Trial A) (bg : Background) (p : Plan H)
    (u : PairId A.n → ℝ) (j : ℕ) : Prop :=
  ∀ (C : Finset (Sym2 H.verts)) (e : Sym2 H.verts),
    Chord R H C e (pinA bg p.i j) → Chord S H C e (pinA bg p.i j) →
    C.card ≤ (pinLimits bg).k → C.erase e ⊆ p.paths →
      (∀ f ∈ C.erase e, f ∉ p.M.edgeSet) ∧
      (∫ t in R.commonSet S, ∑ f ∈ C.erase e, |t-clock H u f| *
        R.kernel S (edgeOf R H e) (edgeOf R H e) t) ≤ R.N ^ (-3 * pinA bg p.i j / 2)

structure Estimates (R S : Trial A) (bg : Background) (p : Plan H)
    (u : PairId A.n → ℝ) : Prop where
  forest : ForestEstimate R S bg p u
  deleted : ∀ j < Powers.count (Gcut bg), RemovedEstimate R S bg p.i j
  chord : ∀ j < Powers.count (Gcut bg), ChordEstimate R S bg p u j

lemma ordinary_small (P : LocalTestParams) (bg : Background)
    (hi : i ≤ (Gcut bg)) (hj : j < Powers.count (Gcut bg)) :
    pinB bg i j < 1/3 - 5*P.nu ∧ pinB bg i j < 1/3 - 3*P.chi := by
  have h := (pin_stage bg hi hj).2.2
  have c := (pinParam bg i).chi_le_ten_neg4
  have v := P.hnu_lt
  have l := P.hlam_lt
  have r := P.chi_le_ten_neg4
  norm_num at c l r
  constructor <;> linarith only [h,c,v,l,r]

theorem estimates {k C₀ d : ℝ} (w : R.WordData S k C₀ d)
    (v : p.Valid bg R) (v' : p.Valid bg S)
    (b : R.PinFacts bg p.i) (c : S.PinFacts bg p.i)
    (tr : R.G.Tests (pinParam bg p.i)) (ts : S.G.Tests (pinParam bg p.i))
    (h : AtTime R bg H p u) (h' : AtTime S bg H p u)
    (money : Budget bg R.N) : Estimates R S bg p u := by
  constructor
  · intro e he np l τ agree
    have he' := edgeSet_mono (show p.U ≤ H.coe from deleteEdges_le _) he
    have qr := forest_floor v he' np
    have qs := forest_floor v' he' np
    refine ⟨fun a => b.off_both c w.left w.right qr qs a (fun hs => a (agree.mpr hs))
      (h.ok _ he) (h'.ok _ he),fun a => ?_⟩
    exact b.matched_both c w.left w.right tr ts qr qs a (agree.mp a)
      (h.centre _ he (b.angle a)) (h'.centre _ he (c.angle (agree.mp a)))
  · intro j hj l
    obtain ⟨hr,ha⟩ := ordinary_small R.L bg b.index hj
    exact ⟨fun x y => R.pin_removed_weak S (e:=R.label l) x y,
      fun x y => R.pin_removed_ordinary S w x y hr (ordinary_small S.L bg b.index hj).1 ha,
      fun _ x y => R.pin_removed_extra S (e:=R.label l) x y⟩
  · intro j hj C e X Y size paths
    obtain ⟨no,step⟩ := X.syncmoment Y b c w.left w.right hj v.2.1 v'.2.1 h h' size money paths
    exact ⟨fun f m => not_in_pair v (no f m),step⟩

end SyncPin
end
end NewtonI.Physical
