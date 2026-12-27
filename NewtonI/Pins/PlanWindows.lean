import NewtonI.Pins.Plan
import NewtonI.Pins.Swap

/-! The witness is chosen once per unstamped graph. The synchronized path
union, marked edges and prescribed edges spend a fixed move budget. -/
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
namespace PinLedger
variable {A : Cover.Family} {H : (Complete A.n).Subgraph} {R : Trial A}
  {bg : Background} {Mp : ℕ} {err c B : ℝ} {herr : 0 < err}
  {D : (Complete A.n).Subgraph} {a s : ℕ → ℝ}

abbrev Good (R : Trial A) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ) : Chart A → Prop :=
  Witness (ranks bg err herr).K (ranks bg err herr).g (ranks bg err herr).r R.N
    (ranks bg err herr).δ (alpha bg) (eps bg err) c B (R.marked (ranks bg err herr).ν)
    R.eventW (R.paperWeight (ranks bg err herr) c B) D s

abbrev Book (n : ℕ) := ∀ H : (Complete n).Subgraph, Plan H

lemma book_exists (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (safe : R.pinCycles bg) (tree : R.smallTrees (pinLimits bg).k (dTree bg err))
    (c B : ℝ) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ) :
    ∃ book : Book A.n, ∀ H ∈ underlying (Good R bg herr c B D s),
      (book H).Valid bg R ∧ (book H).Unrooted bg R := by
  have h (H : (Complete A.n).Subgraph) :
      ∃ p : Plan H, H ∈ underlying (Good R bg herr c B D s) → p.Valid bg R ∧ p.Unrooted bg R := by
    by_cases hH : H ∈ underlying (Good R bg herr c B D s)
    · obtain ⟨X,hX,rfl⟩ := exists_witness_stamp hH
      have hr := witness_rank R (ranks bg err herr) hX
      rw [ranks_g] at hr
      obtain ⟨p,hp⟩ := build_plan herr hs hq safe tree X hr
      exact ⟨p, fun _ => hp⟩
    · exact ⟨⟨0,⊥,[],id,∅⟩, fun h => (hH h).elim⟩
  exact ⟨fun H => (h H).choose, fun H => (h H).choose_spec⟩

def budget (bg : Background) (Mp : ℕ) :=
  Mp + (Gcut bg) + 2 * (Gcut bg) * (pinLimits bg).k

abbrev Plan.iq (p : Plan H) (R : Trial A) := unsyncIQ R (mapLocal H p.paths)

def Plan.move (p : Plan H) (bg : Background) (P : R.Prescribed Mp) :=
  P.edges ∪ markedInside H (R.marked (nu bg)) ∪ mapLocal H p.paths

lemma plan_moves {p : Plan H} (v : p.Valid bg R)
    (hH : H ∈ underlying (Good R bg herr c B D s)) (P : R.Prescribed Mp) :
    (p.move bg P).card ≤ budget bg Mp := by
  obtain ⟨_,_,_,_,_,len,_,_,_,_,card,_⟩ := v
  have path := (mapLocal_card H p.paths).trans (card.trans (Nat.mul_le_mul_right _ len.le))
  have mark : (markedInside H (R.marked (nu bg))).card ≤ (Gcut bg) :=
    (markedInside_card_witness R bg herr hH).le
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add P.card_le mark)) path)

structure WidthData (bg : Background) (R : Trial A) : Prop where
  shift : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N
  big : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20)
  lam : 2 * R.L.lam ≤ (7 : ℝ) / 10
  chi : 3 * R.L.chi ≤ (1 : ℝ) / 20
  nu : 2 * R.L.nu ≤ (9 : ℝ) / 20
  strong : ∀ e : Edge A.n, R.G.isolated R.L e →
    R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
    (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e

lemma plan_windows (hs : R.Stopped) (hq : R.q = qChoice bg err herr)
    (wd : WidthData bg R) {p : Plan H} (v : p.Valid bg R)
    (hH : H ∈ underlying (Good R bg herr c B D s)) (P : R.Prescribed Mp)
    (compat : CompatibleIQ R P (p.iq R)) :
    Windows H R.eventμ A.T R.N (budget bg Mp)
      (pairException R (d2 bg)) (goodQ R bg P (p.iq R)) := by
  have hl : R.L.nu = nu bg := by rw [Trial.L, hq]; rfl
  refine ⟨fun e _ => goodQ_mass R bg P (p.iq R) compat wd.strong e,
    p.move bg P, plan_moves v hH P, ?_⟩
  intro e he out ne x hx y hy
  rw [abs_sub_comm]
  exact good_changes R hs bg P (p.iq R) H (p.move bg P)
    (fun _ _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
    (fun _ h f => Finset.mem_union_left _
      (Finset.mem_union_right _ (fuse_mem_markedInside R hl H h f)))
    (fun _ _ h => Finset.mem_union_right _ h.1)
    wd.shift wd.big wd.lam wd.chi wd.nu e he out ne hx hy

lemma pad {Q E : PairId A.n → Set ℝ} {M : ℕ}
    (w : Windows H R.eventμ A.T R.N M E Q) :
    Windows H R.eventμ A.T R.N (M+1) E Q := by
  obtain ⟨D,d,h⟩ := w.changes
  exact ⟨w.mass,D,Nat.le_succ_of_le d,h⟩
end PinLedger
end
end NewtonI.Physical

