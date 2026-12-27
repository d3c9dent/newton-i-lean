import CoulombR3.Section3.SpreadSelected
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume Lag
variable {B : ExtendedBackground} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {W T A Y U E d r O m : ℝ} {i : PairBin N} {price : ℝ≥0∞} {s₁ : ℝ}
  {y₀ : Config I} {F₁ : ℝ}
namespace Layout
variable {h : Layout D I}

variable {t₀ : Sym2 V → ℝ}

lemma at_line (e : ∀ i, (y₀.1 i).1 = t₀ (h.edge i)) (u v x : V) :
    h.series u v y₀ (t₀ s(u,v)) x = t₀ (line h.tree u v x) := by
  by_cases l : x = u
  · subst x; rw [series,extend_root,line_start]
  obtain ⟨j,m⟩ := (h.reindex u v).surjective ⟨x,l⟩
  have b : (h.reindex u v j).val = x := congrArg Subtype.val m
  rw [←b,series,extend_at,h.reindex_eq,e]

lemma interval (len : 2 ≤ D.dist u v) (e : ∀ i, (y₀.1 i).1 = t₀ (h.edge i))
    (l : ∀ i, (y₀.1 i).1 ∈ Kick.span B) (a : t₀ s(u,v) ∈ Kick.span B)
    (x : d ≤ width h.tree t₀ s(u,v)) (y : width h.tree t₀ s(u,v) ≤ 2*d) :
    (roundTrip h.tree u v len).active B d (h.series u v y₀ (t₀ s(u,v))) := by
  let c := roundTrip h.tree u v len
  have r (i : V) : h.series u v y₀ (t₀ s(u,v)) i ∈ Kick.span B := by
    unfold series extend
    split
    · exact l _
    exact a
  have z : (ringOf h.tree s(u,v)).Nonempty := ⟨_,self_mem ..⟩
  refine ⟨r,fun j => r j,?_,?_⟩
  · obtain ⟨i,m,b⟩ := Finset.exists_mem_eq_sup' z t₀
    obtain ⟨j,n,g⟩ := Finset.exists_mem_eq_inf' z t₀
    obtain ⟨w,k,rfl⟩ := (in_rim (l:=len)).mp m
    obtain ⟨w',k',rfl⟩ := (in_rim (l:=len)).mp n
    refine ⟨⟨w,k⟩,⟨w',k'⟩,?_⟩
    unfold skim
    simp only [at_line e]
    unfold width rightTime leftTime at x
    rw [b,g] at x
    exact x.trans (le_abs_self _)
  intro i j
  simp only [skim,at_line e]
  exact (exceeds ((in_rim (l:=len)).mpr ⟨_,i.2,rfl⟩)
    ((in_rim (l:=len)).mpr ⟨_,j.2,rfl⟩)).trans y

lemma width_small (e : ∀ i, (y₀.1 i).1 = t₀ (h.edge i))
    (l : ∀ i, (y₀.1 i).1 ∈ Kick.span B) (a : t₀ s(u,v) ∈ Kick.span B) :
    width h.tree t₀ s(u,v) ≤ 2 := by
  have r (i) (b : i ∈ ringOf h.tree s(u,v)) : t₀ i ∈ Kick.span B := by
    rw [ring_mk] at b
    rcases Finset.mem_insert.mp b with rfl|m
    · exact a
    have y := (treePath D h.tree u v).edges_subset_edgeSet (List.mem_toFinset.mp m)
    obtain ⟨j,q⟩ := (h.index.trans (lane h.tree h.root h.root)).surjective ⟨i,y⟩
    have b' : h.edge j = i := congrArg Subtype.val q
    rw [←b',←e];exact l j
  have z : (ringOf h.tree s(u,v)).Nonempty := ⟨_,self_mem ..⟩
  obtain ⟨i,m,b⟩ := Finset.exists_mem_eq_sup' z t₀
  obtain ⟨j,n,g⟩ := Finset.exists_mem_eq_inf' z t₀
  rw [width,rightTime,leftTime,b,g]
  linarith [(r i m).2,(r j n).1,B.hTbar_le,B.hT_le_one]
end Layout

end
end CoulombR3.Section3.Spread
