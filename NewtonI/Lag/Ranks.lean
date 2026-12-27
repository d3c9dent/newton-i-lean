-- Adapted from CoulombR3/Section3/LagRanks.lean for the attractive comparison field.
import NewtonI.Lag.Scaled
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

structure Extremes (q : V → ℝ) (i j k : V) : Prop where
  ji : j ≠ i
  ki : k ≠ i
  kj : k ≠ j
  low : ∀ y, q i ≤ q y
  next : ∀ y, y ≠ i → q j ≤ q y
  high : ∀ y, q y ≤ q k

lemma extremes (q : V → ℝ) (size : 3 ≤ Fintype.card V) :
    ∃ i j k, Extremes q i j k := by
  have t : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simpa using
    (show 0 < Fintype.card V by omega))
  obtain ⟨i,hi,a⟩ := Finset.exists_min_image _ q t
  let u := Finset.univ.erase i
  have u₁ : u.card = Fintype.card V-1 :=
    (Finset.card_erase_of_mem hi).trans (by simp)
  obtain ⟨j,hj,b⟩ := Finset.exists_min_image u q (Finset.card_pos.mp (by omega))
  have t₂ : (u.erase j).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hj];omega)
  obtain ⟨k,hk,d⟩ := Finset.exists_max_image _ q t₂
  have h := (Finset.mem_erase.mp hk).2
  refine ⟨i,j,k,(Finset.mem_erase.mp hj).1,(Finset.mem_erase.mp h).1,
    (Finset.mem_erase.mp hk).1,fun _ => a _ (Finset.mem_univ _),
    fun _ l => b _ (Finset.mem_erase.mpr ⟨l,Finset.mem_univ _⟩),?_⟩
  intro x
  by_cases h₁ : x=i
  · subst x;exact a _ (Finset.mem_univ k)
  by_cases h₂ : x=j
  · subst x;exact b _ h
  exact d _ (Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,Finset.mem_univ _⟩⟩)

def leftover (C : ℝ) (n : ℕ) := (C^2)^(n-3)

include g in
lemma ranks (e : Extremes q i j k) :
    (∏ y, (q y)^2) ≤ leftover C (Fintype.card V) * q k ^ 3 * q i ^ 2 * q j := by
  let s := (((Finset.univ.erase i).erase j).erase k)
  have m : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨e.ji,Finset.mem_univ _⟩
  have u : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨e.kj,Finset.mem_erase.mpr ⟨e.ki,Finset.mem_univ _⟩⟩
  have l : (∏ y ∈ s, (q y)^2) ≤ leftover C (Fintype.card V) := by
    have h : s.card = Fintype.card V - 3 := by
      rw [Finset.card_erase_of_mem u,Finset.card_erase_of_mem m,
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    exact (Finset.prod_le_prod₀ (s:=s) (fun t _ => sq_nonneg (q t)) (fun t _ =>
      pow_le_pow_left₀ (g.vel t).le (g.cap t) 2)).trans_eq (by rw [Finset.prod_const,h];rfl)
  have y := g.vel j
  have w := g.vel k
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ←Finset.mul_prod_erase _ _ m,←Finset.mul_prod_erase _ _ u]
  calc
    _ = (∏ y ∈ s, (q y)^2) * q j * (q k ^ 2 * q i ^ 2 * q j) := by unfold s;ring
    _ ≤ leftover C (Fintype.card V) * q k * (q k ^ 2 * q i ^ 2 * q j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul l (e.high j) y.le
        (by unfold leftover;positivity)) (by positivity)
    _ = _ := by ring

lemma away_pair (c : Circuit V) (e : Extremes q i j k) :
    q j ≤ least c q (c.after i) := by
  apply le_min (e.next _ (c.after_ne i))
  apply e.next
  intro f
  apply c.no_return i (by decide : 0 < 2) c.size
  have u := congrArg c.pred f
  rw [c.before_after] at u
  exact (congrArg c.pred u.symm).trans (c.before_after _)

end
end NewtonI.Lag
