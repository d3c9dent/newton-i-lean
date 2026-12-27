-- Adapted from CoulombR3/Section3/LagSecond.lean for the attractive comparison field.
import NewtonI.Lag.First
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

def stretchCost (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) (n : ℕ) :=
  max (2*C) (stretch B L n * (2 * range B L C))

lemma cost_ge (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) (n : ℕ) :
    2*C ≤ stretchCost B L C n := le_max_left ..

def wide (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) (q : V → ℝ) (j : V) :=
  stretchCost B L C (Fintype.card V) * q j

def rate (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) (p q : V → ℝ) (j : V) :=
  content (C*p j) (wide B L C q j)

lemma present (a : P ∈ touch B L c C R p q τ) (j₁ : j ∈ c.trail i) :
    pack B L c τ i P j ∈ box (C*p j) (C*q j) := by
  rw [pack_at j₁]; exact a.2 _

include g in
lemma wide_pos (B : Coarse.Kit) (L : RoughSpatialField) (j : V) :
    0 < wide B L C q j :=
  mul_pos ((mul_pos (by norm_num) g.cp).trans_le (cost_ge ..)) (g.vel j)

include g in
lemma diameter (hj : j ∈ c.trail i) (qp : 0 < Q)
    (pick : width c q i = Q ∨ q j = Q)
    (h : P ∈ touch B L c C R p q τ) (h' : P' ∈ touch B L c C R p q τ)
    (eq : ∀ k, k ≠ i → k ≠ j → pack B L c τ i P k = pack B L c τ i P' k) :
    ‖(pack B L c τ i P j).2 - (pack B L c τ i P' j).2‖ ≤
      wide B L C q j * (width c q i / Q) := by
  rcases pick with e|e
  · rw [e,div_self qp.ne',mul_one]
    refine (norm_sub_le ..).trans ((add_le_add (box_mem.mp (present h hj)).2
      (box_mem.mp (present h' hj)).2).trans ?_)
    rw [←two_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_ge ..) (g.vel _).le
  refine (norm_snd_le (pack B L c τ i P j-pack B L c τ i P' j)).trans
    ((transfer hj eq (near_outer h g i) (near_outer h' g i)).trans ?_)
  rw [wide,e, mul_assoc (stretchCost ..),mul_div_cancel₀ _ qp.ne',
    ←mul_assoc 2,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ((g.vel i).le.trans (le_max_left ..))

include g in
lemma second_price (hj : j ∈ c.trail i) (qp : 0 < Q)
    (pick : width c q i = Q ∨ q j = Q)
    (base : V → PhasePoint) (E : Set PhasePoint) (m : MeasurableSet E)
    (h : ∀ z ∈ E, ∃ u, update (update base j z) i u ∈ slice B L c C R p q τ i) :
    volume E ≤ ENNReal.ofReal (rate B L C p q j) * ENNReal.ofReal ((width c q i / Q)^3) := by
  have ne := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have v (z : PhasePoint) (hz : z ∈ E) :
      ∃ P ∈ touch B L c C R p q τ, pack B L c τ i P j = z ∧
        ∀ k, k ≠ i → k ≠ j → pack B L c τ i P k = base k := by
    obtain ⟨u,P,a,b⟩ := h z hz
    exact ⟨P,a,by rw [b,update_of_ne ne,update_self],fun k t y => by rw [b,update_of_ne t,update_of_ne y]⟩
  have wp : 0 < width c q i := (g.vel i).trans_le (le_max_left ..)
  have ep := mul_pos (wide_pos g B L j) (div_pos wp qp)
  rw [←ENNReal.ofReal_mul' (pow_nonneg (div_pos wp qp).le 3),rate,
    show content (C*p j) (wide B L C q j)*(width c q i/Q)^3 =
        content (C*p j) (wide B L C q j*(width c q i/Q)) by unfold content;ring]
  refine sphere (x₀:=0) m (mul_pos g.cp (g.pos _)).le ep.le ?_ ?_
  · intro z hz
    obtain ⟨P,a,e,_⟩ := v z hz
    rw [←e,sub_zero]
    exact (box_mem.mp (present a hj)).1
  intro x u w a b
  obtain ⟨P,m₁,e,l⟩ := v _ a
  obtain ⟨P',m₂,d,l'⟩ := v _ b
  have z := diameter g hj qp pick m₁ m₂ (fun k t p => (l k t p).trans (l' k t p).symm)
  rw [e,d] at z
  exact z

end
end NewtonI.Lag
