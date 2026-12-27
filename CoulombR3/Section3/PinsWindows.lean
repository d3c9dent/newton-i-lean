import CoulombR3.Section3.PinsClock
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)

variable {T N B c : ℝ} {M : ℕ} {H : G.Subgraph}
  {μ : Sym2 V → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]
  {E Q : Sym2 V → Set ℝ}

/-- Further restrictions, fixed independently of the time draws. A
coordinate that is changed either belongs to the bounded list or is
already confined to a window shorter than one time bin. -/
structure Windows (H : G.Subgraph) (μ : Sym2 V → Measure ℝ)
    (T N : ℝ) (M : ℕ) (E Q : Sym2 V → Set ℝ) : Prop where
  mass : ∀ e ∈ H.edgeSet, (μ e).real univ ≤ 30*(μ e).real (Q e)
  changes : ∃ D : Finset (Sym2 V), D.card ≤ M ∧
    ∀ e ∈ H.edgeSet, e ∉ D → Q e ≠ univ →
      ∀ x ∉ E e, ∀ y ∉ E e, |y-x| < blockLen T N

def admissible (H : G.Subgraph) (T : ℝ) (hn : 3 ≤ N)
    (B : ℝ) (M : ℕ) (E Q : Sym2 V → Set ℝ) : Set (Sym2 V → ℝ) :=
  {t | (∀ e ∈ H.edgeSet, t e ∈ Q e ∧ t e ∉ E e) ∧ Accurate H T hn t B M}

lemma reserve {μ : Measure ℝ} [IsFiniteMeasure μ] {E Q : Set ℝ}
    (m : μ.real univ ≤ 30 * μ.real Q) (e : 120 * μ.real E ≤ μ.real univ) :
    μ.real univ ≤ 40 * μ.real (Q \ E) := by
  have h := (measureReal_mono (μ:=μ) (show Q ⊆ (Q \ E) ∪ E by
    intro t ht; by_cases x : t ∈ E; exact .inr x; exact .inl ⟨ht,x⟩)).trans
    (measureReal_union_le _ _)
  linarith

lemma Windows.pay (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    {P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop}
    (sz : ∀ X, P X → graphSizeD c B (Real.log N) X.1 ≤ 100)
    (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (rare : ∀ e ∈ G.edgeSet, 120*(μ e).real (E e) ≤ (μ e).real univ)
    (limit : ∀ e ∈ G.edgeSet, ∀ u ∉ E e, u ≤ T)
    (p : Windows H μ T N M E Q) :
    (timeProduct μ H).real (retained P (bins V T hn) E H) ≤
      40^H.edgeSet.ncard * (timeProduct μ H).real (admissible H T hn B M E Q) := by
  let D := (Set.toFinite H.edgeSet).toFinset.filter (fun e => Q e ≠ univ)
  have md (e) : e ∈ D ↔ e ∈ H.edgeSet ∧ Q e ≠ univ := by simp [D]
  have sub : (↑D : Set (Sym2 V)) ⊆ H.edgeSet := fun e he => ((md e).mp he).1
  apply lift_mass D sub (fun e => Q e \ E e) pos (fun e he =>
    reserve (p.mass _ (sub he)) (rare _ (H.edgeSet_subset (sub he))))
  intro X hX x hx y hy
  obtain ⟨g,eq⟩ := stampFibre_mem.mp hX
  have olde (e) (he : e ∈ H.edgeSet) : x e ∉ E e :=
    (stamp_of_box hx e (by rwa [eq])).2
  have newe (e) (he : e ∈ H.edgeSet) : mix D (x,y) e ∈ Q e ∧ mix D (x,y) e ∉ E e := by
    by_cases m : e ∈ D
    · simpa [mix,m] using (show y e ∈ Q e ∧ y e ∉ E e from hy e m)
    have u : Q e = univ := by_contra fun h => m ((md e).mpr ⟨he,h⟩)
    simpa [mix,m,u] using olde e he
  refine ⟨newe,?_⟩
  obtain ⟨S,card,narrow⟩ := p.changes
  rw [← eq]
  apply close_times ht hn hb hc hc' X (sz X g) hx _ card
  · intro e he hs
    by_cases m : e ∈ D
    · exact narrow e (sub m) hs ((md e).mp m).2 _ (olde e (sub m)) _ (newe _ (sub m)).2
    simpa [mix,m] using blockLen_pos ht hn
  intro e he
  rw [eq] at he
  exact limit e (H.edgeSet_subset he) _ (newe _ he).2

end
end CoulombR3.Section3.Pins
