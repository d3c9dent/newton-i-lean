import CoulombR3.Section3.CoordinatesMotion
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

variable {p q : V} {F : Path a (Op R3)} {k w : ℝ → ℝ} {s : ℝ}

namespace Layout

def Link (L : Layout V) (p q : V) (s : ℝ) :=
  (L.parent p = some q ∧ L.anchor p = s) ∨ (L.parent q = some p ∧ L.anchor q = s)

lemma Link.valid (l : L.Link p q s) (fit : L.Fits a) : s ∈ Icc 0 a := by
  rcases l with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨le_max_right _ _,fit p⟩
  · exact ⟨le_max_right _ _,fit q⟩

lemma Link.anchor_eq (l : L.Link p q s) (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (u : ℝ) (j : V) (x : R3) : L.column ha A u j x s p = L.column ha A u j x s q := by
  have h := L.measurements ha A fit reg u (fire j x)
  rcases l with ⟨hp,rfl⟩|⟨hq,rfl⟩
  · exact sub_eq_zero.mp ((L.child hp _).symm.trans (h p))
  · exact (sub_eq_zero.mp ((L.child hq _).symm.trans (h q))).symm

def Lever (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (p q : V)
    (Y : ℝ) (w : ℝ → ℝ) := ∀ u, L.off a u → ∀ j x, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
      ‖diff (L.column ha A u j x t) p q‖ ≤ 2*Y*w t

theorem Bound.constant (b : L.Bound ha A Y) (p q : V) :
    L.Lever ha A p q Y (fun _ => 1) := by
  intro u hu j x hx t ht
  rw [mul_one,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_fst_le _).trans (b.2 u hu j x hx t ht p))
    ((norm_fst_le _).trans (b.2 u hu j x hx t ht q)))

theorem Link.moment (l : L.Link p q s) (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (d : Dynamic A) (b : L.Bound ha A Y) : L.Lever ha A p q Y (fun t => |t-s|) := by
  intro u hu j x hx t ht
  let z := L.column ha A u j x
  have e : pos p (z s) = pos q (z s) := congrArg Prod.fst (l.anchor_eq fit reg u j x)
  change ‖pos p (z t) - pos q (z t)‖ ≤ _
  rw [show pos p (z t) - pos q (z t) =
      (pos p (z t) - pos p (z s)) - (pos q (z t) - pos q (z s)) by rw [e,sub_sub_sub_cancel_right],
    mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b.travel d hu hx j p (l.valid fit) ht)
    (b.travel d hu hx j q (l.valid fit) ht))

lemma Lever.bill (r : L.Lever ha A p q Y w) (b : L.Bound ha A Y) (m : Dominates F k)
    (i : IntegrableOn (fun t => w t * k t) (Icc 0 a))
    (h : (∫ t in Icc 0 a, w t * k t) ≤ η) : L.Cost ha A (pair p q F) 0 (4*η) Y := by
  rw [show 4*η = 2*(2*η) by ring]
  refine pair_envelope p q F b (i.const_mul 2) ?_ ?_
  · rw [integral_const_mul]; gcongr
  intro u hu j x hx t ht
  apply ((curve ha F t).le_opNorm _).trans
  calc
    _ ≤ k t * (2*Y*w t) := mul_le_mul (by rw [at_curve ha F ht]; exact m.2 _) (r u hu j x hx t ht)
      (norm_nonneg _) (m.nonneg ht)
    _ = _ := by ring

lemma Bound.weak (b : L.Bound ha A Y) (p q : V) (m : Dominates F k)
    (h : (∫ t in Icc 0 a, k t) ≤ η) : L.Cost ha A (pair p q F) 0 (4*η) Y :=
  (b.constant p q).bill b m (by simpa using m.1.integrableOn_Icc) (by simpa using h)

lemma Link.bill (l : L.Link p q s) (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (d : Dynamic A) (b : L.Bound ha A Y) (m : Dominates F k)
    (h : (∫ t in Icc 0 a, |t-s| * k t) ≤ η) : L.Cost ha A (pair p q F) 0 (4*η) Y :=
  (l.moment fit reg d b).bill b m ((ContinuousOn.mul (by fun_prop) m.1).integrableOn_Icc) h

end Layout

end
end CoulombR3.Section3.Coordinates
