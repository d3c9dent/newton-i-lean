import CoulombR3.Section3.SpeedGrid
import CoulombR3.Section3.SpeedPowers
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

lemma third (pn : 0 < N) (q : N^(-(1/3:ℝ)) ≤ Q) :
    N^(1/3-ρ) ≤ N^(1-ρ)*Q^2 := by
  rw [show 1/3-ρ=1-ρ+(-(1/3:ℝ))*2 by ring, Real.rpow_add pn,
    Real.rpow_mul pn.le,Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) (by positivity)

lemma sub_edge {e : Sym2 (Fin n)} (le : I₀ ≤ D) (m : e ∈ I₀.edgeSet) : e ∈ D.edgeSet :=
  (Set.Finite.mem_toFinset _).mp (mono_edges le ((Set.Finite.mem_toFinset _).mpr m))

structure Stage (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η ρ h : ℝ)
    (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (I₀ D : Full n) (e : LocalEdge P)
    (Q : ℝ) : Prop where
  grown : Grown r B A b₀ η k (labels hn hc) I₀ D
  meet : name e ∈ D.edgeSet
  near : Near r B e Q
  two : Two D (Section3.total B A (labels hn hc)) ((n:ℝ)^h)
  high : ∃ i ∈ D.edgeSet, (n:ℝ)^(1-ρ)*Q^2 ≤ Section3.total B A (labels hn hc) i
  cost : Reduction.loss n (Section3.total B A (labels hn hc)) D ≤ debt r

include run pr row in
lemma grow_pair (hit : alarm r B A ρ h hn hc) :
    ∃ I₀ D e Q, Stage r B A b₀ η ρ h k hn hc I₀ D e Q := by
  obtain ⟨e,f,l,Q,a,j⟩ := hit
  have p := track run.panel.pos pr
  rw [p.size] at j
  have q := a.1
  rw [p.size] at q
  have pn := run.panel.positive
  have t := (Real.rpow_le_rpow_of_exponent_le p.old (show h ≤ 1/3-ρ by
    linarith [row.cap,row.high])).trans (third pn q)
  have u : (n:ℝ)^h ≤ Section3.weight B A e ∧ (n:ℝ)^h ≤ Section3.weight B A f := by
    rcases j with v|v
    · exact ⟨v.1,t.trans v.2⟩
    exact ⟨t.trans v.1,v.2⟩
  have y := Real.one_le_rpow p.old row.hp.le
  obtain ⟨I,c,m₁,m₂,h₁⟩ := pair_seed hn hc l k 0 le_rfl (by norm_num)
    (B:=B) (A:=A) (by simpa using y.trans u.1) (by simpa using y.trans u.2) (.inl (y.trans u.1))
  obtain ⟨D,g⟩ := run.ready.grow run.panel.pos pr I c
  have e₁ := sub_edge g.done.2.2.1 m₁
  have e₂ := sub_edge g.done.2.2.1 m₂
  refine ⟨I,D,e,Q,g,e₁,a,⟨_,e₁,_,e₂,name_ne hn hc l,?_,?_⟩,?_,?_⟩
  · rw [name_cost];exact u.1
  · rw [name_cost];exact u.2
  · rcases j with v|v
    · exact ⟨_,e₂,by rw [name_cost];exact v.2⟩
    exact ⟨_,e₁,by rw [name_cost];exact v.1⟩
  simpa only [zero_add] using g.cost (x:=0) (by linarith [r.ha])

end
end CoulombR3.Section3.VelocityTest
