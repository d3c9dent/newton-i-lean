import CoulombR3.Section3.SpreadHeavier
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (rk : graphNullity (a.J.map H.hom).coe ≤ 1)

variable (ap : 0 < A) (step : η < 1/100) (pres : Pressure U P B A)
    (lic : Licensed r U P B A) (wm : e₀ ∈ S₀) (sel : removed a = selectCut r U B hn hc e₀)

include occ rk in
lemma alternative (p : e₀ ∈ S₀) (miss : e₀ ∉ Set.range (label a.q)) (f : Sym2 (Fin n)) :
    ∃ g ∈ keptSet a, g ∈ S₀ ∧ g ≠ f := by
  have d : ({e₀,f} : Finset _).card < S₀.card :=
    lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      rw [Finset.card_singleton]
      exact loop_card occ.cy)
  obtain ⟨g,mem,z⟩ := Finset.exists_mem_notMem_of_card_lt_card d
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
  exact ⟨_,retained_of_ne rk (occ.subset p) miss (occ.subset mem) z.1,mem,z.2⟩

include vc occ rk ap step pres lic wm sel in
lemma maximum (t : f₀ ∈ (a.J.map H.hom).edgeSet)
    (hi : (n:ℝ)^x ≤ Section3.total B A (labels hn hc) f₀) :
    ∃ f ∈ keptSet a, (n:ℝ)^x ≤ Section3.total B A (labels hn hc) f ∧
      ∃ g ∈ keptSet a, g ∈ S₀ ∧ g ≠ f := by
  have finish (e : Sym2 (Fin n)) (p : e ∈ S₀) (miss : e ∉ Set.range (label a.q))
      (gain : ∃ f ∈ keptSet a, Section3.total B A (labels hn hc) e ≤ Section3.total B A (labels hn hc) f) :
      ∃ f ∈ keptSet a, (n:ℝ)^x ≤ Section3.total B A (labels hn hc) f ∧
        ∃ g ∈ keptSet a, g ∈ S₀ ∧ g ≠ f := by
    by_cases h : f₀ = e
    · obtain ⟨f,l,u⟩ := gain
      subst f₀
      exact ⟨f,l,hi.trans u,alternative occ rk p miss _⟩
    exact ⟨_,retained_of_ne rk (occ.subset p) miss t h,hi,alternative occ rk p miss _⟩
  unfold selectCut at sel
  split at sel
  next h =>
    obtain ⟨f,l,u⟩ := heavier vc occ rk ap step pres lic wm sel h
    exact finish _ wm (off_tree vc sel) ⟨f,l,u.le⟩
  obtain ⟨e,p,y,z⟩ := missing_min vc occ rk ap (Option.map_eq_none_iff.mp sel)
  obtain ⟨f,l,u,_⟩ := alternative occ rk p y e
  exact finish _ p y ⟨f,l,z _ u⟩

include vc occ rk ap step pres lic wm sel in
theorem single_price (et : 0 ≤ η) (bp : 0 ≤ b₁)
    (t : f₀ ∈ (a.J.map H.hom).edgeSet)
    (hi : (n:ℝ)^(M-θ) ≤ Section3.total B A (labels hn hc) f₀) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤
      power n (θ-M-b₁) := by
  obtain ⟨f,l,u,g,v,w,y⟩ := maximum vc occ rk ap step pres lic wm sel t hi
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show θ-M-b₁ = 0-((M-θ)+b₁) by ring]
  apply ENNReal.ofReal_le_ofReal
  refine earned vc ap (F:={f,g}) (Finset.insert_subset l (Finset.singleton_subset_iff.mpr v)) ?_
    (occ.zero rk et bp)
  rw [Real.rpow_add np,Finset.prod_pair y.symm]
  exact mul_le_mul u ((occ.one rk).2 g w) (by positivity) ((by positivity : (0:ℝ) ≤ (n:ℝ)^(M-θ)).trans u)

end
end CoulombR3.Section3.Spread
