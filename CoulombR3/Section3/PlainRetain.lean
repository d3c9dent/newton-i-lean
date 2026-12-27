import CoulombR3.Section3.PlainStopping
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

variable {a : Ticket r g H}

variable {f₀ : Sym2 (Fin n) → LocalEdge P}

abbrev number (r : Coordinates.Range) (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) :=
  Pins.rankH (Pins.actualF f r.ν) H

def amount (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A d bM Z : ℝ) (k b g : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (H : Full n) (u : Pins.Request n) :=
  billed r B A H hn hc g * (Pins.timeProduct (clocks B A hn hc) H).real
    (Pins.eligible B U r.base A d bM (labels hn hc) H
      (by exact_mod_cast hn) Z r.g k b r.ν u)

lemma amount_nn {u : Pins.Request n} :
    0 ≤ amount r B U A d bM Z k b g hn hc H u :=
  mul_nonneg billed_nonneg measureReal_nonneg

theorem Prepared.keep (sel : Selects r B U A bM d ε D₀ Z k n)
    (cmp : Compiler r B A ε D₀ Z b₀ k n) (win : Window r B U bM A d k n)
    (pr : Prepared r B A D₀ Z M₀ hn hc) (s : g < 5*r.K)
    (eq : Equality r B A D₀ Z (labels hn hc) g) (b : ℕ) :
    let Y := pool r B A ε D₀ Z (labels hn hc)
    ∃ T : Full n → Pins.Request n,
      (∀ H ∈ Pins.underlying Y, ∃ a : Ticket r (number r (labels hn hc) H) H,
        a.Compatible B U A ε D₀ Z b₀ k hn hc ∧ T H = a.request) ∧
      boundAt r n g / 2 ≤ ∑ H ∈ Pins.underlying Y,
        amount r B U A d bM Z k b g hn hc H (T H) := by
  intro Y
  obtain ⟨graphs,slot,times⟩ := pr.picked sel s eq
  have t : ∀ H ∈ Pins.underlying Y, ∃ a : Ticket r (number r (labels hn hc) H) H,
        a.Compatible B U A ε D₀ Z b₀ k hn hc := by
    intro H h
    obtain ⟨i,lt,gap⟩ := slot H h
    have w : Request r B A ε D₀ Z b₀ k i hn hc (.plain (H:=H)) :=
      ⟨pr.pref,pr.clean,graphs H h,lt,gap,True.intro⟩
    have l := win.lane P pr.pref 0 (Nat.zero_le _)
    rw [r.initial] at l
    exact ticket cmp w l.some rfl (pool_small h)
  choose f hf using t
  let T := fun H => if m : H ∈ Pins.underlying Y then (f H m).request
    else (⟨0,∅,fun _ => univ,∅⟩ : Pins.Request n)
  have t' (H) (h : H ∈ Pins.underlying Y) : T H = (f H h).request := dite_eq_left h
  refine ⟨T,fun H h => ⟨f H h,hf H h,t' H h⟩,?_⟩
  exact (times k b T (fun H h => (t' H h).symm ▸ (hf H h).valid b)).2

theorem Prepared.compare (sel : Selects r B U A bM d ε D₀ Z k n)
    (cmp : Compiler r B A ε D₀ Z b₀ k n) (win : Window r B U bM A d k n)
    (pr : Prepared r B A D₀ Z M₀ hn hc) (s : g < 5*r.K)
    (eq : Equality r B A D₀ Z (labels hn hc) g) (b : ℕ)
    (w : Tickets r g n → ℝ≥0∞)
    (cover : ∀ H ∈ Pins.underlying (pool r B A ε D₀ Z (labels hn hc)),
      ∀ a : Ticket r g H, a.Compatible B U A ε D₀ Z b₀ k hn hc →
        ENNReal.ofReal (amount r B U A d bM Z k b g hn hc H a.request) ≤ w ⟨H,a⟩) :
    ENNReal.ofReal (boundAt r n g / 2) ≤ ∑ t, w t := by
  obtain ⟨T,t,l⟩ := pr.keep sel cmp win s eq b
  rw [Fintype.sum_sigma]
  refine (ENNReal.ofReal_le_ofReal l).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => amount_nn)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Pins.underlying (pool r B A ε D₀ Z (labels hn hc)))))
  refine Finset.sum_le_sum fun H h => ?_
  by_cases u : number r (labels hn hc) H = g
  · subst g
    obtain ⟨a,c,e⟩ := t H h
    rw [e]
    exact (cover H h a c).trans (Finset.single_le_sum (f:=fun a => w ⟨H,a⟩)
      (fun _ _ => bot_le) (Finset.mem_univ a))
  have v : Pins.rankH (Pins.actualF (labels hn hc) r.ν) H ≠ g := u
  simp only [amount,billed,Pins.retainedCost,Pins.outerWeight,plain29,v,↓reduceIte,
    zero_mul,mul_zero,ENNReal.ofReal_zero,zero_le]

end
end CoulombR3.Section3.FirstEquality
