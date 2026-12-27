-- Adapted from CoulombR3/Section3/LagFixed.lean for the attractive comparison field.
import NewtonI.Lag.Second
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ B.interval)
    (d₁ : 0 < gap c τ i)

def region (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ)
    (c : Circuit V) (i : V) (p q : V → ℝ) (k : V) :=
  if k = c.after i then box R R else box (C*p k) (wide B L C q k)

lemma region_m (k : V) : MeasurableSet (region B L C R c i p q k) := by
  unfold region;split <;>exact box_m

include g
lemma fits_box (h : P ∈ slice B L c C R p q τ i) (k : V) (l : k ≠ i) :
    P k ∈ region B L C R c i p q k := by
  obtain ⟨a,b,rfl⟩ := h
  unfold region
  split
  · rename_i e
    rw [pack_other (by simp [Circuit.trail,e])]
    exact b.1 k
  rename_i e
  have r := box_mem.mp (present b (show k ∈ c.trail i by simp [Circuit.trail,e,l]))
  exact box_mem.mpr ⟨r.1,r.2.trans (mul_le_mul_of_nonneg_right
    ((show C ≤ 2*C from by linarith [g.one]).trans (cost_ge ..)) (g.vel k).le)⟩

lemma rate_eq (k : V) (m : k ≠ c.after i) :
    volume (region B L C R c i p q k) = ENNReal.ofReal (rate B L C p q k) := by
  rw [region,ite_eq_right m];exact box_eq (mul_pos g.cp (g.pos _)).le (wide_pos g B L k).le

omit g in
lemma pick_edge (hi : q i ≤ Q) (hj : q (c.after i) ≤ Q)
    (top : ∃ u, q u = Q) :
    ∃ j ∈ c.trail i, width c q i = Q ∨ q j = Q := by
  have u : c.pred i ∈ c.trail i := c.short i (show 0 < 1 by decide)
    (by have := c.size;omega)
  obtain ⟨j,rfl⟩ := top
  by_cases e : j=i
  · subst j;exact ⟨_,u,.inl (max_eq_left hj)⟩
  by_cases h : j = c.after i
  · subst j;exact ⟨_,u,.inl (max_eq_right hi)⟩
  exact ⟨j,by simp [Circuit.trail,e,h],.inr rfl⟩

include d₁ ok hr in
theorem fixed_volume (data : RoughFieldData B.Tbar B.T)
    (maxi : ∀ i, q i ≤ Q) (top : ∃ i, q i = Q) :
    volume (touch B data.field c C R p q τ) ≤
      ENNReal.ofReal (firstPrice c C p τ i) * ENNReal.ofReal ((width c q i / Q)^3) *
      ENNReal.ofReal (content R R) * ∏ k ∈ c.trail i, ENNReal.ofReal (rate B data.field C p q k) := by
  have qp := (g.vel i).trans_le (maxi _)
  obtain ⟨j,h,d⟩ := pick_edge (maxi i) (maxi (c.after i)) top
  obtain ⟨m,u⟩ := slice_mp (c:=c) (C:=C) (R:=R) (p:=p) (q:=q) (τ:=τ) i data
  let S := region B data.field C R c i p q
  have ne := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
  rw [u]
  refine (charge_pair (fun _ => volume) m ne S (fun _ => region_m _)
    (fun p t k l _ => fits_box g t k l) (first_price g ok d₁ data)
    (second_price g h qp d)).trans_eq ?_
  have v : (∏ k ∈ c.trail i, ENNReal.ofReal (rate B data.field C p q k)) =
      ∏ k ∈ c.trail i, volume (S k) :=
    Finset.prod_congr rfl fun k l => (rate_eq g _ (Finset.mem_erase.mp l).1).symm
  rw [v, ←rate_eq (B:=B) (L:=data.field) (R:=R) g j (Finset.mem_erase.mp h).1]
  have y : c.after i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨c.after_ne i,Finset.mem_univ _⟩
  have z : volume (S (c.after i)) = ENNReal.ofReal (content R R) := by
    simp only [S,region,ite_true];exact box_eq hr hr
  rw [←z,Circuit.trail]
  have w {x} (hx : x ∈ Finset.univ.erase i) :=
    Finset.mul_prod_erase (Finset.univ.erase i) (fun k => volume (S k)) hx
  have e := (w (Finset.mem_erase.mp h).2).trans (w y).symm
  change _ * (volume (S j) * _) * _ = _
  rw [mul_comm (volume (S j)),←mul_assoc,mul_assoc _ (volume (S j)),e]
  ring

end
end NewtonI.Lag
