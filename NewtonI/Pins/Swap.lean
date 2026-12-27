import NewtonI.Pins.Layer
/-! The one-seed replacement works with any previously selected forest. -/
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

lemma swap_pay {A : Cover.Family} (R : Trial A) (hs : R.Stopped)
    (bg : Background) {M : ℕ} {c B : ℝ}
    {H : (Complete A.n).Subgraph} {h : PairId A.n} {Q : PairId A.n → Set ℝ}
    (win : Windows H R.eventμ A.T R.N M (pairException R (d2 bg)) Q)
    (hh : h ∈ H.edgeSet)
    (hd : R.deep (R.label h))
    (hmass : 1 ≤ (R.newtimeMeasure hs hd).real univ)
    (htrav : ∀ t ∈ R.traverse hs hd, t ∉ pairException R (d2 bg) h)
    (ht : 0 < A.T) (hn : 3 ≤ R.N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (rare : ∀ e ∈ (Complete A.n).edgeSet,
      120 * (R.eventμ e).real (pairException R (d2 bg) e) ≤
        (R.eventμ e).real univ)
    (limit : ∀ e ∈ (Complete A.n).edgeSet, ∀ u ∉ pairException R (d2 bg) e,
      u ≤ A.T)
    {Good : Chart A → Prop}
    (sz : ∀ X, Good X → graphSizeD c B (Real.log R.N) X.1 ≤ 100) :
    let Qn := fun e => if e = h then R.traverse hs hd else Q e
    (timeProduct R.eventμ H).real
        (retained Good (bins (Fin A.n) A.T R.P.sample) (pairException R (d2 bg)) H) ≤
      40 ^ H.edgeSet.ncard *
        (timeProduct (R.targetFamily hs hd) H).real
          (admissible H A.T R.P.sample B (M+1)
            (pairException R (d2 bg)) Qn) := by
  intro Qn
  have hkey : key (R.label h) = h := key_label_eq R (H.edgeSet_subset hh)
  let Dredraw := (Set.toFinite H.edgeSet).toFinset.filter (fun e => Qn e ≠ univ)
  have md (e) : e ∈ Dredraw ↔ e ∈ H.edgeSet ∧ Qn e ≠ univ := by
    simp [Dredraw]
  have hsub : (↑Dredraw : Set (PairId A.n)) ⊆ H.edgeSet :=
    fun e he => ((md e).mp he).1
  have hhR : h ∈ Dredraw :=
    (md h).mpr ⟨hh, by
      simp [Qn, traverse_ne_univ R hs hd]⟩
  obtain ⟨D, hD, changes⟩ := win.changes
  let Dmove := insert h D
  have hmove : Dmove.card ≤ M+1 :=
    (Finset.card_insert_le h D).trans (Nat.add_le_add hD le_rfl)
  have hseedMove : h ∈ Dmove := Finset.mem_insert_self _ _
  have hmassQ := win.mass
  have hsame : ∀ e, e ∉ Dredraw →
      R.auxFamily hs hd e = R.eventμ e := by
    intro e he
    have : e ≠ h := fun eq => he (eq ▸ hhR)
    have : e ≠ key (R.label h) := by rwa [hkey]
    exact R.auxFamily_same hs hd this
  have hmassEq : ∀ e ∈ Dredraw,
      (R.auxFamily hs hd e).real univ = (R.eventμ e).real univ := by
    intro e he
    by_cases eh : e = h
    · subst eh
      simpa [hkey] using R.auxFamily_mass hs hd hmass
    · have : e ≠ key (R.label h) := by rwa [hkey]
      simp [R.auxFamily_same hs hd this]
  have hpos : ∀ e ∈ (Complete A.n).edgeSet, 0 < (R.eventμ e).real univ :=
    fun e _ => R.event_pos_mass e
  have hmassPay : ∀ e ∈ Dredraw,
      (R.eventμ e).real univ ≤
        40 * (R.auxFamily hs hd e).real
          (Qn e \ pairException R (d2 bg) e) := by
    intro e he
    by_cases eh : e = h
    · have htr : R.traverse hs hd \ pairException R (d2 bg) h =
          R.traverse hs hd :=
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun t ht => htrav t ht)
      have hQh : Qn e \ pairException R (d2 bg) e = R.traverse hs hd := by
        simp [Qn, eh, htr]
      rw [hQh, eh]
      have haux : R.auxFamily hs hd h = R.newtimeAux hs hd := by
        simp [Trial.auxFamily, hkey]
      rw [haux, R.newtimeAux_traverse hs hd hmass, R.event_mass]
      have : 0 ≤ R.eventW h := (R.event_pos h).le
      linarith
    · have hQe : Qn e = Q e := by simp [Qn, eh]
      have hsame' : R.auxFamily hs hd e = R.eventμ e := by
        have : e ≠ key (R.label h) := by rwa [hkey]
        exact R.auxFamily_same hs hd this
      rw [hsame']
      simpa [hQe] using reserve (hmassQ e (hsub he))
        (rare e (H.edgeSet_subset (hsub he)))
  have hpay := lift_mass_two_measure (μ := R.eventμ) (μ' := R.auxFamily hs hd)
    Dredraw hsub (fun e => Qn e \ pairException R (d2 bg) e)
    hsame hmassEq hpos hmassPay
    (T := admissible H A.T R.P.sample B (M+1)
      (pairException R (d2 bg)) Qn)
    (fun X hX x hx y hy => by
      obtain ⟨g, eq⟩ := stampFibre_mem.mp hX
      have olde (e) (he : e ∈ H.edgeSet) : x e ∉ pairException R (d2 bg) e :=
        (stamp_of_box hx e (by rwa [eq])).2
      have newe (e) (he : e ∈ H.edgeSet) :
          mix Dredraw (x, y) e ∈ Qn e ∧
            mix Dredraw (x, y) e ∉ pairException R (d2 bg) e := by
        by_cases m : e ∈ Dredraw
        · simpa [mix, m] using hy e m
        · have u : Qn e = univ := by_contra fun hq => m ((md e).mpr ⟨he, hq⟩)
          simpa [mix, m, u] using olde e he
      refine ⟨newe, ?_⟩
      rw [← eq]
      apply close_times ht hn hb hc hc' X (sz X g) hx _ hmove
      · intro e he hsE
        have heH : e ∈ H.edgeSet := by rwa [eq] at he
        by_cases m : e ∈ Dredraw
        · by_cases eh : e = h
          · exact (hsE (eh ▸ hseedMove)).elim
          · have hQe : Q e ≠ univ := by
              have := ((md e).mp m).2
              simpa [Qn, eh] using this
            have hchg := changes e heH (fun hmem => hsE (Finset.mem_insert_of_mem hmem))
              hQe _ (olde e heH) _ ((newe e heH).2)
            simpa [mix, m] using hchg
        · simpa [mix, m] using blockLen_pos ht hn
      · intro e he
        have heH : e ∈ H.edgeSet := by rwa [eq] at he
        exact limit e (H.edgeSet_subset heH) _ (newe _ heH).2)
  have hcmp := R.timeProduct_aux_real_le_target hs hd hmass
    (by rwa [hkey]) (admissible H A.T R.P.sample B (M+1)
      (pairException R (d2 bg)) Qn)
  exact hpay.trans (mul_le_mul_of_nonneg_left hcmp (by positivity))


end PinLedger
end
end NewtonI.Physical
