import NewtonI.Pins.Close
import NewtonI.Pins.Scales
import CoulombR3.Section3.PinsLists
import CoulombR3.Section3.MomentSyncBudget

/-! Newton-I §6.1. Select a vacant interval in the *witnessing graph*,
and the whole intervening list. The ambient distinguished set still uses
the largest test parameter. -/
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


def pinTop (bg : Background) : LocalTestParams :=
  { testParams bg with
    nu := nuPin bg
    hnu_pos := nuPin_pos bg
    hnu_lt := (nuPin_le_nu bg).trans_lt (nu_small bg) }

def pinParam (bg : Background) (i : ℕ) : LocalTestParams :=
  Powers.param (alpha_pos bg) (pinTop bg) (Gcut bg) i

def pinA (bg : Background) (i : ℕ) := Powers.fine (Gcut bg) (alpha bg) (pinLevels bg i)
def pinB (bg : Background) (i : ℕ) := Powers.wide (Gcut bg) (alpha bg) (pinLevels bg i)
def pinErr (bg : Background) (err : ℝ) := min err (pinLevels bg ((Gcut bg)+1))

lemma pinErr_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < pinErr bg err := lt_min herr (pinLevels_pos bg _)
lemma pinErr_le (bg : Background) (err : ℝ) : pinErr bg err ≤ err := min_le_left _ _

lemma pin_d2_small (bg : Background) {i : ℕ} (hi : i ≤ (Gcut bg) + 1) :
    d2 bg < pinLevels bg i / 100000 := by
  have h := (pinLevels_strictAnti bg) (show i < (Gcut bg) + 2 by omega)
  linarith only [d2_le_pin bg, h, pinLevels_pos bg i]

lemma pin_slots (bg : Background) : Slots (Gcut bg) (pinLevels bg) (d2 bg) :=
  Powers.slots (alpha_pos bg) (nuPin_pos bg) (d2_pos bg) (pin_d2_small bg le_rfl)

def pinPowers (bg : Background) {err : ℝ} (herr : 0 < err) {i : ℕ} (hi : i ≤ (Gcut bg)) :
    CoordPowers (Powers.count (Gcut bg)) :=
  Powers.list (alpha_pos bg) (nuPin_pos bg) (eps_pos bg (pinErr_pos bg herr))
    ((eps_err bg (pinErr_pos bg herr)).le.trans (min_le_right _ _)) i hi

theorem pin_stage (bg : Background) {i j : ℕ} (hi : i ≤ (Gcut bg))
    (hj : j < Powers.count (Gcut bg)) :
    100000 * pinLevels bg (i+1) < pinA bg i j ∧
      pinA bg i j < pinB bg i j ∧ pinB bg i j < (pinParam bg i).chi/10000 := by
  let L := pinPowers bg (show (0:ℝ) < 1 by norm_num) hi
  let l : Fin (Powers.count (Gcut bg)) := ⟨j, hj⟩
  exact ⟨(PinMoment.stage_gaps L l).1, L.ha_le_b l, L.b_lt_chi_div l⟩

structure PinLimits (bg : Background) where
  low : ℝ
  pos : 0 < low
  k : ℕ
  tests : ∀ i ≤ (Gcut bg), ∀ j < Powers.count (Gcut bg),
    0 < pinA bg i j ∧ pinA bg i j < alpha bg ∧ low ≤ pinB bg i j ∧
    0 < pinB bg i j ∧ pinB bg i j < lam bg / 10 ∧
    Sync.size (Gcut bg) (pinB bg i j) ≤ k ∧ pinA bg i j < pinB bg i j ∧
    pinA bg i j * (Sync.size (Gcut bg) (pinB bg i j) : ℝ) < min (alpha bg) (1/100)

lemma seedK_ge (bg : Background) {b : ℝ} (h : seedB bg ≤ b) :
    Sync.size (Gcut bg) b ≤ seedK bg := by
  unfold seedK Sync.size
  exact Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) (seedB_pos bg) h)

lemma seedB_le_pin (bg : Background) {i j : ℕ} (hi : i ≤ Gcut bg)
    (hj : j < Powers.count (Gcut bg)) : seedB bg ≤ pinB bg i j := by
  have k := pin_stage bg hi hj
  have l : seedB bg ≤ pinLevels bg (i+1) :=
    (pinLevels_strictAnti bg).antitone (by omega)
  linarith only [l,k.1,k.2.1,pinLevels_pos bg (i+1)]

/-- Use the same bounds for every growth and reduction, including the primary cycle test. -/
def pinLimits (bg : Background) : PinLimits bg := by
  refine ⟨seedB bg,seedB_pos bg,seedK bg,?_⟩
  intro i hi j hj
  obtain ⟨a,b,_,c,e,_,f,g⟩ := (Powers.tests (Gcut bg) (alpha_pos bg) (pinTop bg)).choose_spec.2.choose_spec
    i hi j hj
  have h := seedB_le_pin bg hi hj
  exact ⟨a,b,h,c,e,seedK_ge bg h,f,g⟩

lemma limits_cost (bg : Background) (v : ℝ) :
    (pinLimits (bg.withCost v)).k = (pinLimits bg).k ∧
    (pinLimits (bg.withCost v)).low = (pinLimits bg).low := ⟨rfl,rfl⟩

variable {A : Cover.Family} (R : Trial A)

abbrev Trial.pinQ (e : PairId A.n) := R.G.Q (R.label e)

lemma pin_gap (bg : Background) (X : Chart A)
    (hr : stampedRank (R.marked (nu bg)) X.1 < (Gcut bg)) :
    ∃ i ≤ (Gcut bg), Gap X.1.sub R.pinQ R.N (pinLevels bg) i := by
  refine gap_exists X.1.sub R.one R.pinQ (pin_slots bg) ?_ (distinguished_small X hr)
  intro e he hq
  rw [upper, pinLevels_zero] at hq
  exact paired_edge_marked R R.one (nuPin_le_nu bg) (X.1.sub.edgeSet_subset he) hq

def pinPairs (H : (Complete A.n).Subgraph) (v : ℝ) : SimpleGraph H.verts where
  Adj u w := u ≠ w ∧ s(u.val,w.val) ∈ H.edgeSet ∧
    R.pinQ s(u.val,w.val) ≤ R.N ^ (-(1/3:ℝ)+v)
  symm := ⟨fun u w h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
    by simpa [Sym2.eq_swap] using h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pinPairs_le (H : (Complete A.n).Subgraph) (v : ℝ) :
    pinPairs R H v ≤ H.coe := fun _ _ h => h.2.1

lemma pin_level_le (bg : Background) (i : ℕ) : pinLevels bg i ≤ nu bg :=
  (pinLevels_le_nuPin bg i).trans (nuPin_le_nu bg)

lemma pinPairs_fuse (bg : Background) {err : ℝ} (herr : 0 < err)
    (hq : R.q = qChoice bg err herr) (H : (Complete A.n).Subgraph) (i : ℕ)
    (u w : H.verts) (h : (pinPairs R H (pinLevels bg (i+1))).Adj u w) :
    R.G.fuse R.L (R.label s(u.val,w.val)) := by
  have hl : R.L.nu = nu bg := by rw [Trial.L, hq]; rfl
  exact h.2.2.trans (Real.rpow_le_rpow_of_exponent_le R.one
    (add_le_add le_rfl ((pin_level_le bg _).trans hl.ge)))

def Trial.pinCycles (bg : Background) : Prop :=
  ∀ i ≤ (Gcut bg), ∀ j < Powers.count (Gcut bg),
    R.cycleSafe (Sync.size (Gcut bg) (pinB bg i j)) (pinA bg i j) (pinB bg i j)

end
end NewtonI.Physical


