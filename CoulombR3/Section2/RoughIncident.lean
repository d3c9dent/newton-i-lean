import CoulombR3.Section2.RoughPackedIntegral
open Set SimpleGraph MeasureTheory
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {X : Type*} [Fintype X] [DecidableEq X]
    (D : SimpleGraph X) (ht : D.IsTree) [DecidableRel D.Adj] (root : X) (H : SimpleGraph X)

def roughChild (x y : X) : Prop :=
  ∃ hy : 0 < D.dist root y, treeParent D ht root y hy = x ∧ H.Adj x y

open Classical in
noncomputable def roughIncident {a b : ℝ} (F : X → RoughPin → ℝ → R3)
    (hi : ∀ x p, IntegrableOn (F x p) (Icc a b)) (p : X → RoughPin) :
    RoughVertexForces X a b :=
  ⟨fun x => if h : ∃ y, roughChild D ht root H x y then -F h.choose (p h.choose)
    else if ∃ y, roughChild D ht root H y x then F x (p x) else 0,
    by
      intro x
      split
      · exact (hi _ _).neg
      split
      · exact hi _ _
      exact integrableOn_zero⟩

variable {a b : ℝ} (F : X → RoughPin → ℝ → R3)
    (hi : ∀ x p, IntegrableOn (F x p) (Icc a b))

theorem roughIncident_signs
    (hm : ∀ {v x y}, H.Adj v x → H.Adj v y → x = y)
    (p : X → RoughPin) {x y : X} (h : roughChild D ht root H x y) :
    (roughIncident D ht root H F hi p).force x = -F y (p y) ∧
    (roughIncident D ht root H F hi p).force y = F y (p y) := by
  have hx : ∃ z, roughChild D ht root H x z := ⟨y,h⟩
  have eq := hm hx.choose_spec.choose_spec.2 h.choose_spec.2
  have hn : ¬ ∃ z, roughChild D ht root H y z := by
    rintro ⟨z,hz⟩
    have e := hm hz.choose_spec.2 h.choose_spec.2.symm
    subst z
    obtain ⟨hy,ey,_⟩ := h
    obtain ⟨hu,eu,_⟩ := hz
    have h1 := (treeParent_spec D ht root y hy).2
    have h2 := (treeParent_spec D ht root x hu).2
    rw [ey] at h1
    rw [eu] at h2
    omega
  have hy : ∃ z, roughChild D ht root H z y := ⟨x,h⟩
  simp only [roughIncident,dif_pos hx,dif_neg hn,if_pos hy,eq,and_self]

theorem roughIncident_inputs (hf : ∀ x, Measurable (Function.uncurry (F x))) :
    let g := roughIncident D ht root H F hi
    (∀ p q, (∀ x (hx : 0 < D.dist root x),
      H.Adj (treeParent D ht root x hx) x → p x = q x) → g p = g q) ∧
    (∀ x, Measurable fun z : (X → RoughPin) × ℝ => (g z.1).force x z.2) ∧
    (∀ p q x, p x = q x →
      (∀ y (hy : 0 < D.dist root y), treeParent D ht root y hy = x → p y = q y) →
      (g p).force x = (g q).force x) := by
  intro g
  constructor
  · intro p q he
    have eq (x y) (h : roughChild D ht root H x y) : p y = q y := by
      obtain ⟨hy,rfl,ha⟩ := h
      exact he y hy ha
    suffices h : (g p).force = (g q).force by
      cases hp : g p
      cases hq : g q
      rw [hp,hq] at h
      simp_all only [RoughVertexForces.mk.injEq]
    funext x
    simp only [g,roughIncident]
    split
    · rename_i h
      rw [eq _ _ h.choose_spec]
    split
    · rename_i h
      rw [eq _ _ h.choose_spec]
    rfl
  constructor
  · intro x
    have m (y : X) : Measurable fun z : (X → RoughPin) × ℝ => F y (z.1 y) z.2 :=
      (hf y).comp (f := fun z : (X → RoughPin) × ℝ => (z.1 y,z.2)) (((measurable_pi_apply y).comp measurable_fst).prodMk measurable_snd)
    classical
    by_cases h : ∃ y, roughChild D ht root H x y
    · simp only [g,roughIncident,dif_pos h,Pi.neg_apply]
      exact (m _).neg
    by_cases h' : ∃ y, roughChild D ht root H y x
    · simpa only [g,roughIncident,dif_neg h,if_pos h'] using m x
    simp only [g,roughIncident,dif_neg h,if_neg h',Pi.zero_apply]
    exact measurable_const
  · intro p q x hx he
    simp only [g,roughIncident,hx]
    split
    · rename_i h
      rw [he _ h.choose_spec.choose h.choose_spec.choose_spec.1]
    rfl
end CoulombR3.Section2
