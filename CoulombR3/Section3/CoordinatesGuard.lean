import CoulombR3.Section3.CoordinatesScreen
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


open Sync Reduction.Blocks PinMoment Layout
variable {P Q : GroupSystem n} {V : Set (Fin n)} {T : Twin P Q}
    {L : Layout V} {M : SimpleGraph V} {S R : Finset (Sym2 V)}
    {i j p q : V} {u t : ℝ} {x : R3} {d : V → ℕ}

def Stops (L : Layout V) (M : SimpleGraph V) (i j : V) :=
  (∃ B, Closed L M B ∧ i ∉ B ∧ j ∈ B) ∨
  (∃ k l, M.Reachable i k ∧ M.Reachable j l ∧ L.Link k l (L.anchor i) ∧ L.anchor i = L.anchor j)

def Guard (L : Layout V) (M : SimpleGraph V) (R : Finset (Sym2 V)) (e : Sym2 V) :=
  (∃ B, Closed L M B ∧ (∀ i ∈ e, i ∉ B) ∧ (∀ f ∈ R, ∀ j ∈ f, j ∈ B)) ∧
    ∀ i j, s(i,j) = e → Stops L M i j

variable (o : L.Rooted M d) (fit : L.Fits (duration P Q))
include o fit

lemma Stops.zero (h : Stops L M i j) (hu : u ∈ common P Q) (x : R3) :
    pos j (L.column T.ha (T.ref M) u i x u) = 0 := by
  rcases h with ⟨B,h,z,m⟩ | ⟨k,l,h,k',link,e⟩
  · have y := h.vanish (T:=T) o fit z m hu x hu
    exact congrArg Prod.fst y
  apply entry_position (T.isolated M) i j u x (link.valid fit) hu
  have reg := T.ref_reg o fit
  have z := o.anchor_zero fit reg (T.isolated M) hu i x (show M.Reachable i i from .rfl)
  intro v hv
  have y := o.together fit reg (k'.symm.trans hv) u i x
  rw [← o.anchor k',← e] at y
  rw [← y,← link.anchor_eq fit reg u i x]
  exact z k h

lemma Guard.silent {e : Sym2 V} (g : Guard L M R e) (dis : Disjoint (edges M) R)
    (reg : (L.matrix T.ha (T.base (edges M ∪ R))).det ≠ 0)
    (eq : s(p,q) = e) : L.Silent T.ha (T.base (edges M ∪ R)) p q := by
  subst e
  obtain ⟨⟨B,c,no,sup⟩,f⟩ := g
  intro u hu i hi x
  have a := Ioo_subset_Icc_self hu.1
  rw [c.equal o fit (no i (Sym2.mem_iff.mpr hi)) sup dis reg a x a,sep,sub_apply]
  rcases hi with rfl|rfl
  · rw [o.instant fit (T.ref_reg o fit) (T.isolated M) a i x .rfl,(f i q rfl).zero o fit a x,sub_self]
  rw [o.instant fit (T.ref_reg o fit) (T.isolated M) a i x .rfl,
    (f i p Sym2.eq_swap).zero o fit a x,sub_self]

end
end CoulombR3.Section3.Coordinates
