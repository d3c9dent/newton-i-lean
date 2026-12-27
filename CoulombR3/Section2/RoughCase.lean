import CoulombR3.Section2.RoughWitness
open Set SimpleGraph MeasureTheory
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1 RoughWitness
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

def roughCase (τ : Ω → Fin n → ℝ) (hard : Fin n → Prop) (δ : ℝ)
    (i : Fin n) (r : Fin 4) (p : Ω) (t : ℝ) : Prop :=
  δ^3 < |τ p i - t| ∧ ∃ b, RoughShortStop (τ p) δ t i b ∧ RoughShortRoute (τ p) hard i b r

theorem roughCase_witness (τ : Ω → Fin n → ℝ) (hard : Fin n → Prop) (δ : ℝ)
    (i : Fin n) (r : Fin 4) (hm : ∀ i, Measurable fun p => τ p i) :
    RoughWitness (roughCase τ hard δ i r) := by
  have route (b : Ω → ℝ → ℝ) (mb : ∀ t, Measurable fun p => b p t)
      (cb : ∀ p, Continuous (b p)) :
      RoughWitness fun p t => RoughShortRoute (τ p) hard i (b p t) r := by
    unfold RoughShortRoute
    by_cases h : r = 0
    · simp only [h,ite_true]
      exact static _
    simp only [h,ite_false]
    refine (static _).conj (exFin _ fun j => (static _).conj ((static _).conj ?_))
    by_cases hr : r = 1
    · simp only [hr,ite_true,mem_uIcc]
      exact ((RoughWitness.le (fun _ => hm j) (fun _ => continuous_const)
        (fun _ => hm i) (fun _ => continuous_const)).conj
        (RoughWitness.le (fun _ => hm i) (fun _ => continuous_const) mb cb)).disj
        ((RoughWitness.le mb cb (fun _ => hm i) (fun _ => continuous_const)).conj
          (RoughWitness.le (fun _ => hm i) (fun _ => continuous_const)
            (fun _ => hm j) (fun _ => continuous_const)))
    by_cases hs : r = 2
    · simp only [hr,ite_false,hs,ite_true,show (2:Fin 4) ≠ 1 by decide]
      exact (RoughWitness.lt (fun _ => hm i) (fun _ => continuous_const)
        (fun _ => hm j) (fun _ => continuous_const)).conj
        (RoughWitness.lt (fun _ => hm i) (fun _ => continuous_const) mb cb)
    simp only [hr,hs,ite_false]
    exact (RoughWitness.lt (fun _ => hm j) (fun _ => continuous_const)
      (fun _ => hm i) (fun _ => continuous_const)).conj
      (RoughWitness.lt mb cb (fun _ => hm i) (fun _ => continuous_const))
  have he : roughCase τ hard δ i r = fun p t =>
      δ^3 < |τ p i - t| ∧ ((i.val+1 = n ∧ RoughShortRoute (τ p) hard i t r) ∨
      ∃ j : Fin n, (j.val = i.val+1 ∧ j.val+1 = n) ∧ |τ p j-t| ≤ δ^3 ∧
        δ ≤ |τ p i-τ p j| ∧ RoughShortRoute (τ p) hard i (τ p j) r) := by
    funext p t
    simp only [roughCase,RoughShortStop]
    exact propext (and_congr_right fun _ => by
      constructor
      · rintro ⟨b,(⟨a,rfl⟩|⟨j,hj,hl,rfl,h1,h2⟩),h⟩
        · exact Or.inl ⟨a,h⟩
        · exact Or.inr ⟨j,⟨hj,hl⟩,h1,h2,h⟩
      · rintro (⟨a,h⟩|⟨j,⟨hj,hl⟩,h1,h2,h⟩)
        · exact ⟨t,Or.inl ⟨a,rfl⟩,h⟩
        · exact ⟨τ p j,Or.inr ⟨j,hj,hl,rfl,h1,h2⟩,h⟩)
  rw [he]
  refine RoughWitness.conj ?_ (((static _).conj (route (fun _ t => t)
    (fun _ => measurable_const) (fun _ => continuous_id))).disj (exFin _ fun j =>
      (static _).conj (RoughWitness.conj ?_ (RoughWitness.conj ?_
        (route (fun p _ => τ p j) (fun _ => hm j) (fun _ => continuous_const))))))
  · apply RoughWitness.lt
    · exact fun _ => measurable_const
    · exact fun _ => continuous_const
    · exact fun _ => ((hm i).sub measurable_const).abs
    · exact fun _ => (continuous_const.sub continuous_id).abs
  · apply RoughWitness.le
    · exact fun _ => ((hm j).sub measurable_const).abs
    · exact fun _ => (continuous_const.sub continuous_id).abs
    · exact fun _ => measurable_const
    · exact fun _ => continuous_const
  · apply RoughWitness.le
    · exact fun _ => measurable_const
    · exact fun _ => continuous_const
    · exact fun _ => ((hm i).sub (hm j)).abs
    · exact fun _ => continuous_const

end CoulombR3.Section2
