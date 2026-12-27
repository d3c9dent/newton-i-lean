import CoulombR3.Section3.AnchorEstimate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

structure Only (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (D₀' : Full n) (e : LocalEdge P) : Prop where
  mem : name e ∈ D₀'.edgeSet
  peak : (n:ℝ)^mu₀ ≤ Section3.weight B A e
  next : ∀ j ∈ D₀'.edgeSet, j ≠ name e → Section3.total B A (labels hn hc) j ≤ (n:ℝ)^mu₁

lemma scales_lt : mu₁ < mu₀ := by norm_num [mu₁,mu₀]

lemma upper_eta (num : Numbers r θ η) : η < mu₁ := by
  linarith [num.grow,num.funds.2.2,mu₁_pos]

namespace Only
variable (u : Only B A hn hc (a.J.map H.hom) e)
include u num
include g in
lemma incident (v : Fin n) (p : v ∈ (a.J.map H.hom).verts)
    (z : Fin n) (ne : v ≠ z) (out : s(v,z) ≠ name e) :
    bulkWeight P B.T A v z ≤ (n:ℝ)^mu₁ := by
  rw [←price_eq hn hc B A ne]
  by_cases h : s(v,z) ∈ (a.J.map H.hom).edgeSet
  · exact u.next _ h out
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (not_lt.mp (mt (all_incident g p ne) h)).trans
    (Real.rpow_le_rpow_of_exponent_le pn (upper_eta num).le)

include g
lemma both : IsSmall P B A e.left e.right ∧ IsSmall P B A e.right e.left := by
  have h : (a.J.map H.hom).Adj e.left e.right := u.mem
  constructor
  · intro z hz hr
    exact incident num g u _ h.fst_mem _ hz (by simp [name,Ne.symm hr,Ne.symm hz])
  intro z hz hl
  exact incident num g u _ h.snd_mem _ hz (by simp [name,Ne.symm hl,Ne.symm hz])

omit g in
include vc in
lemma kept (ap : 0 < A) : ∃ i : Core a.q a.J, label a.q i.val = name e := by
  have p : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨j,m,h⟩ := keep_one vc ap (show coarse r H a.mode < mu₀ from
    by linarith [num.high a,num.pos,scales_lt]) u.mem (by rw [name_cost];exact u.peak)
  obtain ⟨s,t⟩ := Finset.mem_inter.mp m
  have b := (Set.Finite.mem_toFinset _).mp t
  have d : j = name e := by
    by_contra eq
    exact (Real.rpow_lt_rpow_of_exponent_lt p scales_lt).not_ge (h.trans (u.next _ b eq))
  obtain ⟨j',q,rfl⟩ := Finset.mem_image.mp s
  rw [Subgraph.edgeSet_map] at b
  obtain ⟨y,hy,ey⟩ := b
  have yj : y = j' := embed_inj H ey
  exact ⟨⟨⟨_,mem_edgeFinset.mp q⟩,yj ▸ hy⟩,d⟩
end Only

end
end CoulombR3.Section3.Anchor
