import CoulombR3.Section3.WindowAdded
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

include rk in
lemma all_kept : keptSet a = Reduction.edges (a.J.map H.hom) := by
  have empty := count_inside a.tree a.held a.conn
  rw [rank_map _ a.conn,rk,Finset.card_eq_zero] at empty
  refine Finset.inter_eq_right.mpr fun j m => ?_
  by_contra h
  have z : j ∈ omitted a.q ∩ Reduction.edges (a.J.map H.hom) :=
    Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨mono_edges (mapped_le a.J) m,h⟩,m⟩
  simp [empty] at z

include pair rk et hit in
lemma tree_price :
    inverseTree a.q a.J (Section3.total B A (labels hn hc))*Section3.weight B A f ≤
      (Section3.weight B A e)⁻¹ := by
  let w := Section3.total B A (labels hn hc)
  let S := Reduction.edges (a.J.map H.hom)
  have em : name e ∈ S := (Set.Finite.mem_toFinset _).mpr pair.first
  have fm : name f ∈ S := (Set.Finite.mem_toFinset _).mpr pair.next
  have ne := name_ne hn hc pair.adj
  have remain : (∏ j ∈ (S.erase (name e)).erase (name f), (w j)⁻¹) ≤ 1 := by
    have bound (j) (m : j ∈ (S.erase (name e)).erase (name f)) : 1 ≤ w j := by
      obtain ⟨l,h⟩ := Finset.mem_erase.mp m
      obtain ⟨q,x⟩ := Finset.mem_erase.mp h
      exact (fresh_pair et pair j ((Set.Finite.mem_toFinset _).mp x) q l).2 rk
    exact Finset.prod_le_one₀ (fun j m => inv_nonneg.mpr (zero_le_one.trans (bound j m)))
      (fun j m => inv_le_one_of_one_le₀ (bound j m))
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have fp := (Real.rpow_pos_of_pos np _).trans_le pair.enough
  have ep : 0 ≤ Section3.weight B A e := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hit.big
  change (∏ j ∈ keptSet a, (w j)⁻¹)*_ ≤ _
  rw [all_kept rk,show Reduction.edges (a.J.map H.hom) = S from rfl,
    ←Finset.mul_prod_erase S (fun j => (w j)⁻¹) em,
    ←Finset.mul_prod_erase (S.erase (name e)) (fun j => (w j)⁻¹)
      (Finset.mem_erase.mpr ⟨ne.symm,fm⟩),
    show w (name e) = _ from name_cost B A hn hc e,
    show w (name f) = _ from name_cost B A hn hc f,
    mul_assoc,mul_assoc,mul_comm _ (Section3.weight B A f),←mul_assoc (Section3.weight B A f)⁻¹,inv_mul_cancel₀ fp.ne',one_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ep) remain

end
end CoulombR3.Section3.WindowTest
