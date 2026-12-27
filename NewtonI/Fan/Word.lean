import NewtonI.Fan.Labels
import NewtonI.Fan.Path

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

def pull_fanWordPhase (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin k → PhasePoint) : Fin (k + 2) → ℝ → PhasePoint :=
  Fin.snoc (Fin.cons left (fun i t => B.Φ t (z i))) right

private theorem fanWordPhase_zero (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin k → PhasePoint) : pull_fanWordPhase B left right z 0 = left := by
  simp [pull_fanWordPhase, ← Fin.castSucc_zero]

private theorem fanWordPhase_inner (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin k → PhasePoint) (i : Fin k) :
    pull_fanWordPhase B left right z i.succ.castSucc = (fun t => B.Φ t (z i)) := by
  rw [pull_fanWordPhase, Fin.snoc_castSucc, Fin.cons_succ]

private theorem fanWordPhase_last (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin k → PhasePoint) : pull_fanWordPhase B left right z (Fin.last (k + 1)) = right := by
  simp [pull_fanWordPhase]

private theorem fanWordPhase_restrict (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin (k + 1) → PhasePoint) (j : Fin (k + 2)) :
    pull_fanWordPhase B left right z j.castSucc =
      pull_fanWordPhase B left (fun t => B.Φ t (z (Fin.last k))) (fun i => z i.castSucc) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [fanWordPhase_last]
    have hi : (Fin.last (k + 1)).castSucc = (Fin.last k).succ.castSucc := Fin.ext (by simp)
    rw [hi, fanWordPhase_inner]
  · refine Fin.cases ?_ (fun a => ?_) i
    · simpa only [Fin.castSucc_zero] using (fanWordPhase_zero B left right z).trans
        (fanWordPhase_zero B left _ (fun i => z i.castSucc)).symm
    · have he : a.succ.castSucc.castSucc = a.castSucc.succ.castSucc := Fin.ext (by simp)
      rw [he, fanWordPhase_inner, fanWordPhase_inner]

namespace FanWalk

/-- In the ordered coordinate space, the original substitution reads the
phase at the left end, the prescribed internal coordinate, or the right end. -/
theorem pull_ordered_substitute_phase {N k : ℕ} (W : FanWalk N) (hk : W.nEdge = k + 1)
    (B : NewtonBackground) (left right : ℝ → PhasePoint) (z : Fin k → PhasePoint)
    (i : Fin (k + 2)) (t : ℝ) :
    W.pull_substitute B left right
      (fun l => z (Fin.cast (by omega : W.nEdge - 1 = k) (W.orderedLabels.symm l)))
      (Fin.cast (by omega : k + 2 = W.nEdge + 1) i) t =
        pull_fanWordPhase B left right z i t := by
  classical
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [fanWordPhase_last]
    have hi : ¬ W.IsInternal (Fin.cast (by omega : k + 2 = W.nEdge + 1)
        (Fin.last (k + 1))) := by simp [IsInternal, hk]
    rw [pull_substitute, dite_eq_right hi, ite_eq_right]
    simp [hk]
  · refine Fin.cases ?_ (fun a => ?_) j
    · rw [Fin.castSucc_zero, fanWordPhase_zero]
      have hi : ¬ W.IsInternal (Fin.cast (by omega : k + 2 = W.nEdge + 1) 0) := by
        simp [IsInternal]
      rw [pull_substitute, dite_eq_right hi]
      simp
    · rw [fanWordPhase_inner]
      let j := Fin.cast (by omega : k + 2 = W.nEdge + 1) a.succ.castSucc
      have hi : W.IsInternal j := by simp [IsInternal, j, hk]
      let c := Fin.cast (by omega : k = W.nEdge - 1) a
      have hlabel : ∀ hmem : W.vert j ∈ W.sampleLabels,
          W.orderedLabels c = ⟨W.vert j, hmem⟩ := by
        intro hmem
        apply Subtype.ext
        change W.vert ⟨c.val + 1, _⟩ = W.vert j
        congr 1
      change W.pull_substitute B left right
        (fun l => z (Fin.cast (by omega : W.nEdge - 1 = k) (W.orderedLabels.symm l))) j t = _
      rw [pull_substitute, dite_eq_left hi]
      have hindex : ∀ hmem : W.vert j ∈ W.sampleLabels,
          W.orderedLabels.symm ⟨W.vert j, hmem⟩ = c :=
        fun hmem => (W.orderedLabels.symm_apply_eq).2 (hlabel hmem).symm
      rw [hindex]
      congr 2

/-- Membership in the original Borel cylinder, expressed in the exact edge
order used in the path integral. -/
theorem pull_orderedHitTest_iff_word {N k : ℕ} (W : FanWalk N) (hk : W.nEdge = k + 1)
    (B : NewtonBackground) (s b : ℝ) (left right : ℝ → PhasePoint) (z : Fin k → PhasePoint) :
    (fun i => z (Fin.cast (by omega : W.nEdge - 1 = k) i)) ∈ W.pull_orderedHitTest B s b left right ↔
    ∀ j : Fin (k + 1), ∃ t ∈ Icc 0 s,
      fanHitScore b (pull_fanWordPhase B left right z j.castSucc t)
        (pull_fanWordPhase B left right z j.succ t) < 5 * b := by
  have h (j : Fin (k + 1)) (t : ℝ) :
      let j' := Fin.cast hk.symm j
      let x := fun l => z (Fin.cast (by omega : W.nEdge - 1 = k) (W.orderedLabels.symm l))
      W.pull_substitute B left right x j'.castSucc t = pull_fanWordPhase B left right z j.castSucc t ∧
      W.pull_substitute B left right x j'.succ t = pull_fanWordPhase B left right z j.succ t :=
    ⟨W.pull_ordered_substitute_phase hk B left right z j.castSucc t,
      W.pull_ordered_substitute_phase hk B left right z j.succ t⟩
  change (∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s,
    fanHitScore b (W.pull_substitute B left right _ j.castSucc t)
      (W.pull_substitute B left right _ j.succ t) < 5 * b) ↔ _
  constructor
  · intro hh j
    obtain ⟨t, ht, hscore⟩ := hh (Fin.cast hk.symm j)
    exact ⟨t, ht, by simpa only [(h j t).1, (h j t).2] using hscore⟩
  · intro hh j
    let i := Fin.cast hk j
    obtain ⟨t, ht, hscore⟩ := hh i
    have h' := h i t
    have he : Fin.cast hk.symm i = j := Fin.ext rfl
    dsimp only at h'
    rw [he] at h'
    exact ⟨t, ht, by rwa [h'.1, h'.2]⟩

end FanWalk

/-- If every word edge has a large test at its chosen scale, the word is in
the fixed-scale event controlled by the whole-path moment. -/
theorem pull_fanWord_largePath (B : NewtonExtended) {s b C : ℝ} (hs : s ≤ B.T)
    (k : ℕ) (left right : ℝ → PhasePoint) (z : Fin k → PhasePoint)
    (p q : Fin (k + 1) → ℝ)
    (h : ∀ j, ENNReal.ofReal ((b ^ 2)⁻¹) ≤
      WTest (Icc 0 s) C (p j) (q j)
        (fun t => (pull_fanWordPhase B.toNewtonBackground left right z j.castSucc t).1)
        (fun t => (pull_fanWordPhase B.toNewtonBackground left right z j.castSucc t).2)
        (fun t => (pull_fanWordPhase B.toNewtonBackground left right z j.succ t).1)
        (fun t => (pull_fanWordPhase B.toNewtonBackground left right z j.succ t).2)) :
    pull_FanLargePath B (Icc 0 s) C b (fun t => (left t).1) (fun t => (left t).2)
      (fun t => (right t).1) (fun t => (right t).2) k p q z := by
  have hreplace (p q : ℝ) (a v a' v' : ℝ → R3)
      (h₁ : EqOn a a' (Icc 0 s)) (h₂ : EqOn v v' (Icc 0 s)) (Y U : ℝ → R3) :
      WTest (Icc 0 s) C p q a v Y U = WTest (Icc 0 s) C p q a' v' Y U := by
    exact setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp only [WIntegrand, h₁ ht, h₂ ht]
  induction k generalizing right with
  | zero =>
    simpa only [pull_FanLargePath, Fin.castSucc_zero, show (0 : Fin 1).succ = Fin.last 1 by rfl,
      fanWordPhase_zero, fanWordPhase_last] using h 0
  | succ k ih =>
    let R (t : ℝ) := B.Φ t (z (Fin.last k))
    let R' (t : ℝ) := B.Ψ 0 t (z (Fin.last k))
    have heq : EqOn R R' (Icc 0 s) :=
      fun t ht => (B.hΨ_zero t ⟨ht.1, ht.2.trans hs⟩ _).symm
    have hrest := ih R (fun i => z i.castSucc) (fun i => p i.castSucc)
      (fun i => q i.castSucc) (fun j => by
        have hh := h j.castSucc
        rw [← Fin.castSucc_succ, fanWordPhase_restrict, fanWordPhase_restrict] at hh
        exact hh)
    have hlast := h (Fin.last (k + 1))
    rw [Fin.succ_last, fanWordPhase_last] at hlast
    have hi : (Fin.last (k + 1)).castSucc = (Fin.last k).succ.castSucc := Fin.ext (by simp)
    rw [hi, fanWordPhase_inner] at hlast
    change pull_FanLargePath B (Icc 0 s) C b (fun t => (left t).1) (fun t => (left t).2)
      (fun t => (R' t).1) (fun t => (R' t).2) k (fun i => p i.castSucc)
        (fun i => q i.castSucc) (fun i => z i.castSucc) ∧ _
    refine ⟨?_, ?_⟩
    · have hcongr : ∀ (m : ℕ) (p q : Fin (m + 1) → ℝ) (w : Fin m → PhasePoint),
          pull_FanLargePath B (Icc 0 s) C b (fun t => (left t).1) (fun t => (left t).2)
            (fun t => (R t).1) (fun t => (R t).2) m p q w ↔
          pull_FanLargePath B (Icc 0 s) C b (fun t => (left t).1) (fun t => (left t).2)
            (fun t => (R' t).1) (fun t => (R' t).2) m p q w := by
        intro m p q w
        cases m <;> simp only [pull_FanLargePath]
        all_goals
          rw [WTest_comm]
          rw [hreplace _ _ _ _ _ _ (fun t ht => congrArg Prod.fst (heq ht))
            (fun t ht => congrArg Prod.snd (heq ht)), WTest_comm]
      exact (hcongr k _ _ _).mp hrest
    · rw [← hreplace _ _ _ _ _ _ (fun t ht => congrArg Prod.fst (heq ht))
        (fun t ht => congrArg Prod.snd (heq ht))]
      exact hlast


private theorem fanRootedChain_edges {n : ℕ} (root : PhasePoint)
    (z : Fin n → PhasePoint) (E : Fin n → Set (PhasePoint × PhasePoint)) :
    z ∈ fanRootedChain root n E ↔ ∀ j : Fin n, (Fin.cons (α := fun _ => PhasePoint) root z j.castSucc, z j) ∈ E j := by
  induction n with
  | zero => simp [fanRootedChain]
  | succ n ih =>
    have hlast :
        Fin.lastCases (motive := fun _ => PhasePoint) root (fun i : Fin n => z i.castSucc)
          (if h : n = 0 then Fin.last n else ⟨n - 1, by omega⟩) =
            Fin.cons (α := fun _ => PhasePoint) root z (Fin.last n).castSucc := by
      cases n with
      | zero =>
        change Fin.lastCases (motive := fun _ => PhasePoint) root _ (Fin.last 0) = root
        rw [Fin.lastCases_last]
      | succ n =>
        simp only [Nat.succ_ne_zero, dite_false, Nat.add_one_sub_one]
        have he : (⟨n, by omega⟩ : Fin (n + 1 + 1)) = (Fin.last n).castSucc := Fin.ext rfl
        rw [he, Fin.lastCases_castSucc]
        have he' : (Fin.last (n + 1)).castSucc = ((Fin.last n).castSucc).succ :=
          Fin.ext (by simp)
        rw [he', Fin.cons_succ]
    change ((fun i : Fin n => z i.castSucc) ∈
        fanRootedChain root n (fun i => E i.castSucc) ∧ _) ↔ _
    rw [ih, hlast]
    have hfirst (j : Fin n) :
        Fin.cons (α := fun _ => PhasePoint) root (fun i : Fin n => z i.castSucc) j.castSucc =
          Fin.cons (α := fun _ => PhasePoint) root z j.castSucc.castSucc := by
      refine Fin.cases ?_ (fun i => ?_) j.castSucc
      · simp
      · rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ]
    simp only [hfirst]
    exact ⟨fun h j => Fin.lastCases h.2 (fun i => h.1 i) j,
      fun h => ⟨fun i => h i.castSucc, h (Fin.last n)⟩⟩

private theorem fanWordPhase_rev (B : NewtonBackground) {k : ℕ} (left right : ℝ → PhasePoint)
    (z : Fin k → PhasePoint) (j : Fin (k + 2)) :
    pull_fanWordPhase B right left (fun i => z i.rev) j =
      pull_fanWordPhase B left right z j.rev := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [fanWordPhase_last, Fin.rev_last, fanWordPhase_zero]
  · refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero, fanWordPhase_zero]
      rw [Fin.rev_zero_eq_top]
      exact (fanWordPhase_last B left right z).symm
    · rw [fanWordPhase_inner, Fin.rev_castSucc, Fin.rev_succ, ← Fin.castSucc_succ, fanWordPhase_inner]

/-- Relations with one designated short edge, after deleting the final
edge. The first relation ignores the fictitious initial phase point and uses
the prescribed left trajectory. -/
theorem pull_fanWord_short_chain (B : NewtonBackground) {n : ℕ}
    (left right : ℝ → PhasePoint) (Short Hit : (ℝ → PhasePoint) → (ℝ → PhasePoint) → Prop)
    (j₀ : Fin n) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : ∀ j : Fin n, MeasurableSet {xy : PhasePoint × PhasePoint |
      let X := if j.val = 0 then left else (fun t => B.Φ t xy.1)
      if j = j₀ then Short X (fun t => B.Φ t xy.2) else Hit X (fun t => B.Φ t xy.2)})
    (hshort : ∀ j : Fin n, ∀ x : PhasePoint,
      let X := if j.val = 0 then left else (fun t => B.Φ t x)
      (phaseDensity (B.f 0)).real {y | Short X (fun t => B.Φ t y)} ≤ a)
    (hhit : ∀ j : Fin n, ∀ x : PhasePoint,
      let X := if j.val = 0 then left else (fun t => B.Φ t x)
      (phaseDensity (B.f 0)).real {y | Hit X (fun t => B.Φ t y)} ≤ c) :
    (Measure.pi (fun _ : Fin n => phaseDensity (B.f 0))).real
      {z | ∀ j : Fin n, (if j = j₀ then Short else Hit)
        (pull_fanWordPhase B left right z j.castSucc.castSucc)
        (pull_fanWordPhase B left right z j.castSucc.succ)} ≤ a * c ^ (n - 1) := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let E (j : Fin n) := {xy : PhasePoint × PhasePoint |
    let X := if j.val = 0 then left else (fun t => B.Φ t xy.1)
    if j = j₀ then Short X (fun t => B.Φ t xy.2) else Hit X (fun t => B.Φ t xy.2)}
  let d (j : Fin n) := if j = j₀ then a else c
  have hslice (j : Fin n) (x : PhasePoint) : μ.real {y | (x, y) ∈ E j} ≤ d j := by
    by_cases hj : j = j₀
    · simpa [E, d, hj] using hshort j x
    · simpa [E, d, hj] using hhit j x
  have hroot := (fan_rooted_chain_probability μ 0 n E d hm
    (fun j => by dsimp [d]; split <;> assumption) hslice).2
  have hsub : {z | ∀ j : Fin n, (if j = j₀ then Short else Hit)
        (pull_fanWordPhase B left right z j.castSucc.castSucc)
        (pull_fanWordPhase B left right z j.castSucc.succ)} ⊆ fanRootedChain 0 n E := by
    intro z hz
    apply (fanRootedChain_edges 0 z E).2
    intro j
    have hr : pull_fanWordPhase B left right z j.castSucc.succ = (fun t => B.Φ t (z j)) := by
      rw [← Fin.castSucc_succ, fanWordPhase_inner]
    have hl : pull_fanWordPhase B left right z j.castSucc.castSucc =
        (if j.val = 0 then left else (fun t => B.Φ t (Fin.cons (α := fun _ => PhasePoint) 0 z j.castSucc))) := by
      by_cases hj : j.val = 0
      · have hej : j.castSucc = 0 := Fin.ext hj
        simp only [hej, hj, ite_true, Fin.castSucc_zero, fanWordPhase_zero]
      · let i : Fin n := ⟨j.val - 1, by omega⟩
        have hej : j.castSucc = i.succ := Fin.ext (by dsimp [i]; omega)
        rw [hej, ite_eq_right hj, Fin.cons_succ, fanWordPhase_inner]
    have hz := hz j
    rw [hl, hr] at hz
    by_cases hj : j = j₀
    · simpa [E, hj] using hz
    · simpa [E, hj] using hz
  refine ((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans hroot).trans_eq ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have hconst : ∏ j ∈ Finset.univ.erase j₀, d j = c ^ (n - 1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase j₀, c := Finset.prod_congr rfl fun j hj => by
        simp [d, (Finset.mem_erase.mp hj).1]
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀)]; simp
  rw [hconst]
  simp [d]


/-- Delete an end edge different from the designated short edge. The last
edge can be retained by conditioning from the right endpoint in reversed
coordinate order. The bound counts the possible designated edges once. -/
theorem pull_fanWord_short_class (B : NewtonBackground) {n : ℕ} (hn : 0 < n)
    (left right : ℝ → PhasePoint) (Short Hit : (ℝ → PhasePoint) → (ℝ → PhasePoint) → Prop)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hSymS : ∀ X Y, Short X Y → Short Y X) (hSymH : ∀ X Y, Hit X Y → Hit Y X)
    (hMeasS : ∀ (ρ : ℝ → PhasePoint), (ρ = left ∨ ρ = right) →
      MeasurableSet {xy : PhasePoint × PhasePoint | Short ρ (fun t => B.Φ t xy.2)})
    (hMeasH : ∀ (ρ : ℝ → PhasePoint), (ρ = left ∨ ρ = right) →
      MeasurableSet {xy : PhasePoint × PhasePoint | Hit ρ (fun t => B.Φ t xy.2)})
    (hMeasSS : MeasurableSet {xy : PhasePoint × PhasePoint |
      Short (fun t => B.Φ t xy.1) (fun t => B.Φ t xy.2)})
    (hMeasHH : MeasurableSet {xy : PhasePoint × PhasePoint |
      Hit (fun t => B.Φ t xy.1) (fun t => B.Φ t xy.2)})
    (hshort : ∀ X, (X = left ∨ X = right ∨ ∃ x, X = (fun t => B.Φ t x)) →
      (phaseDensity (B.f 0)).real {y | Short X (fun t => B.Φ t y)} ≤ a)
    (hhit : ∀ X, (X = left ∨ X = right ∨ ∃ x, X = (fun t => B.Φ t x)) →
      (phaseDensity (B.f 0)).real {y | Hit X (fun t => B.Φ t y)} ≤ c) :
    (Measure.pi (fun _ : Fin n => phaseDensity (B.f 0))).real
      {z | (∀ j : Fin (n + 1), Hit (pull_fanWordPhase B left right z j.castSucc)
          (pull_fanWordPhase B left right z j.succ)) ∧
        ∃ j : Fin (n + 1), Short (pull_fanWordPhase B left right z j.castSucc)
          (pull_fanWordPhase B left right z j.succ)} ≤
      (n + 1 : ℝ) * (a * c ^ (n - 1)) := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let P := Measure.pi (fun _ : Fin n => μ)
  let A (L R : ℝ → PhasePoint) (j₀ : Fin n) : Set (Fin n → PhasePoint) :=
    {z | ∀ j : Fin n, (if j = j₀ then Short else Hit)
        (pull_fanWordPhase B L R z j.castSucc.castSucc) (pull_fanWordPhase B L R z j.castSucc.succ)}
  have hA (L R : ℝ → PhasePoint) (hL : L = left ∨ L = right) (j₀ : Fin n) :
      P.real (A L R j₀) ≤ a * c ^ (n - 1) := by
    have hcand (j : Fin n) (x : PhasePoint) :
        (if j.val = 0 then L else (fun t => B.Φ t x)) = left ∨
          (if j.val = 0 then L else (fun t => B.Φ t x)) = right ∨
          ∃ x', (if j.val = 0 then L else (fun t => B.Φ t x)) = (fun t => B.Φ t x') := by
      split
      · exact hL.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨x, rfl⟩)
    exact pull_fanWord_short_chain B L R Short Hit j₀ ha hc
      (fun j => by
        by_cases h0 : j.val = 0
        · simp only [h0, ite_true]
          by_cases hj : j = j₀
          · simpa only [hj, ite_true] using hMeasS L hL
          · simpa only [hj, ite_false] using hMeasH L hL
        · simp only [h0, ite_false]
          by_cases hj : j = j₀
          · simpa only [hj, ite_true] using hMeasSS
          · simpa only [hj, ite_false] using hMeasHH)
      (fun j x => hshort _ (hcand j x)) (fun j x => hhit _ (hcand j x))
  let ρ : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let rev := MeasurableEquiv.piCongrLeft (fun _ : Fin n => PhasePoint) ρ
  have hrev (z : Fin n → PhasePoint) (i : Fin n) : rev z i = z i.rev := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => PhasePoint) ρ z i.rev
    change rev z (i.rev.rev) = z i.rev at h
    rwa [Fin.rev_rev] at h
  have hpres : MeasurePreserving rev P P := measurePreserving_piCongrLeft (fun _ : Fin n => μ) ρ
  let first : Fin n := ⟨0, hn⟩
  have hAr : P.real (rev ⁻¹' A right left first) ≤ a * c ^ (n - 1) := by
    have hEq : P (rev ⁻¹' A right left first) = P (A right left first) := by
      rw [← rev.map_apply, hpres.map_eq]
    rw [Measure.real, hEq, ← Measure.real]
    exact hA right left (Or.inr rfl) first
  have hsubset :
      {z | (∀ j : Fin (n + 1), Hit (pull_fanWordPhase B left right z j.castSucc)
          (pull_fanWordPhase B left right z j.succ)) ∧
        ∃ j : Fin (n + 1), Short (pull_fanWordPhase B left right z j.castSucc)
          (pull_fanWordPhase B left right z j.succ)} ⊆
      (⋃ j : Fin n, A left right j) ∪ (rev ⁻¹' A right left first) := by
    rintro z ⟨hz, j, hj⟩
    revert hj
    refine Fin.lastCases ?_ (fun i hi => ?_) j
    · intro hj
      right
      intro i
      have hrev' : rev z = fun i => z i.rev := funext (hrev z)
      rw [hrev', fanWordPhase_rev, fanWordPhase_rev, Fin.rev_castSucc, Fin.rev_succ]
      by_cases hi : i = first
      · subst i
        rw [ite_eq_left rfl]
        have he : first.castSucc.rev = Fin.last n := Fin.ext (by simp [first])
        rw [he]
        exact hSymS _ _ hj
      · rw [ite_eq_right hi]
        exact hSymH _ _ (hz i.castSucc.rev)
    · left
      refine mem_iUnion.mpr ⟨i, fun k => ?_⟩
      by_cases hk : k = i
      · subst k
        exact (ite_eq_left rfl).symm ▸ hi
      · exact (ite_eq_right hk).symm ▸ hz k.castSucc
  change P.real _ ≤ _
  refine (measureReal_mono (h₂ := measure_ne_top _ _) hsubset).trans ?_
  have hsum : P.real (⋃ j : Fin n, A left right j) ≤ (n : ℝ) * (a * c ^ (n - 1)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => hA left right (Or.inl rfl) j)
  exact (measureReal_union_le _ _).trans ((add_le_add hsum hAr).trans_eq (by ring))

end CoulombR3.Section2
