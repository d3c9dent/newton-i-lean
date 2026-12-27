import CoulombR3.Section3.StopShell
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

namespace Family
variable (h : Family B A P)
include h

variable {f : (x : X) → LocalEdge (P x)}

lemma pair (p : LocalTestParams) (a : Fixed e) (b : Fixed f) :
    Detect B.T fun x => pairAt B p A (e x) (f x) := by
  have d (j : ℕ) : Measurable (fun x => (P x).N^(1-p.rho) * LocalEdge.dyadicScale j^2) :=
    (h.number.pow_const _).mul measurable_const
  have u : Measurable (fun x => (P x).N^(1-p.rhoStar) * (e x).initialScale^2) :=
    (h.number.pow_const _).mul ((h.scale_init a).pow_const _)
  unfold pairAt
  refine Detect.either (Detect.any ?_) (Detect.either ?_ ?_)
  · intro j _
    have m := h.marked a j
    exact (((Gauge.fixed (h.number.pow_const p.lam)).le (h.wt a (E:=fun x => (e x).scaleWindow j) m)).either
      ((Detect.known (Known.le measurable_const (h.number.pow_const (-p.sigma)))).both
        ((Gauge.fixed (h.number.pow_const (-p.a))).le (h.d a (E:=fun x => (e x).scaleWindow j) m)))).both
      ((Gauge.fixed (d j)).le (h.fullW b))
  · exact ((Gauge.fixed (h.number.pow_const _)).le (h.fullW b)).both
      (((Gauge.fixed (h.number.pow_const _)).le (h.fullD a)).both
        ((Gauge.fixed (h.number.pow_const _)).le (h.spreadG a)))
  exact ((Gauge.fixed u).le (h.fullW a)).both
    ((Gauge.fixed (h.number.pow_const _)).le (h.fullW b))
end Family

abbrev Pairs (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}
def asEdge {Q : GroupSystem n} (c : Q.cls = fun _ => 0) (a : Pairs n) : LocalEdge Q :=
  ⟨a.val,a.property,by simp [GroupSystem.sim,c,a.property.ne]⟩
def meet (a b : Pairs n) :=
  a.val ≠ b.val ∧ (a.val.1 = b.val.1 ∨ a.val.1 = b.val.2 ∨ a.val.2 = b.val.1 ∨ a.val.2 = b.val.2)
lemma meet_iff {Q : GroupSystem n} (c : Q.cls = fun _ => 0) (a b : Pairs n) :
    meet a b ↔ (asEdge c a).Adj (asEdge c b) := by
  exact and_congr (not_congr ⟨fun e => Subtype.ext e,fun e => congrArg (fun j : LocalEdge Q => j.val) e⟩) Iff.rfl

lemma fixed_pair (c : ∀ x, (P x).cls = fun _ => 0) (a : Pairs n) :
    Fixed fun x => asEdge (c x) a := ⟨a.val.1,a.val.2,fun _ => rfl,fun _ => rfl⟩

lemma Family.pair_hit (h : Family B A P) (p : LocalTestParams) :
    Detect B.T fun x t => ∃ e f : LocalEdge (P x), e.Adj f ∧ pairAt B p A e f t := by
  let c := fun x => (h.flow x).one
  let q a b x := pairAt B p A (asEdge (c x) a) (asEdge (c x) b)
  have d (a : Pairs n) : Detect B.T fun x t => ∃ b, meet a b ∧ q a b x t :=
    Detect.take fun b _ => h.pair p (fixed_pair c a) (fixed_pair c b)
  refine (Detect.some d).congr ?_
  intro x t _
  constructor
  · rintro ⟨a,b,m,v⟩; exact ⟨_,_,(meet_iff _ _ _).mp m,v⟩
  rintro ⟨e,f,m,v⟩
  exact ⟨⟨e.val,e.property.1⟩,⟨f.val,f.property.1⟩,(meet_iff (c x) _ _).mpr m,v⟩

end
end CoulombR3.Section3.Stop
