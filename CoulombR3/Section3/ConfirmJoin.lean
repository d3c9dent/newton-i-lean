import CoulombR3.Section3.ConfirmFrozen
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open Anchor
variable {g : Frame D I} {X₀ : ℝ → Anchor.Pair}


variable {J : Type} [Fintype J] {h₂ : Slots G (I ⊕ Fin 2)}
    {ρ : I → RoughPin → ℝ≥0∞} {u₀ : I → ℝ} {p₀ : I → RoughPin}
    {F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞}


namespace Slots
variable (h₂ : Slots G (I ⊕ Fin 2))

def allTimes (t : I → ℝ) (q : Fin 2 → ℝ) := h₂.fill 0 (Sum.elim t q)

lemma allTimes_m : Measurable (uncurry h₂.allTimes) := by
  refine (h₂.fill_m 0).comp (Measurable.of_eval ?_)
  rintro (i | j)
  · exact (measurable_pi_apply i).comp measurable_fst
  exact (measurable_pi_apply j).comp measurable_snd

lemma at_chord (t : I → ℝ) (q : Fin 2 → ℝ) (j : Fin 2) :
    h₂.allTimes t q (h₂.edge (.inr j)) = q j := h₂.fill_edge _ _ (.inr j)

lemma at_tree (t : I → ℝ) (q : Fin 2 → ℝ) (i : I) :
    h₂.allTimes t q (h₂.edge (.inl i)) = t i := h₂.fill_edge _ _ (.inl i)

theorem joined {f : (Sym2 V → ℝ) → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ t, ∫⁻ q, f (h₂.allTimes t q)) = Model.timeMass G.edgeFinset f := by
  rw [← h₂.volume_eq m]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ Fin 2 => ℝ)
  have s : MeasurePreserving e.symm (volume.prod volume) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  refine Eq.trans ?_ (s.lintegral_comp (m.comp (h₂.fill_m 0)))
  exact (lintegral_prod (fun a => f (h₂.fill 0 (e.symm a)))
    ((m.comp (h₂.fill_m 0)).comp e.symm.measurable).aemeasurable).symm

def pair (F : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞)
    (z : V → PhasePoint) (t : I → ℝ) :=
  ∫⁻ q, F z (h₂.allTimes t q)

lemma pair_m (m : Measurable (uncurry F₀)) : Measurable (uncurry (h₂.pair F₀)) :=
  Measurable.lintegral_prod_right' (m.comp
    (measurable_fst.fst.prodMk (h₂.allTimes_m.comp (measurable_fst.snd.prodMk measurable_snd))))

lemma change_order (m : Measurable (uncurry F₀))
    (s : Finset V) :
    (∫⁻ t, Model.mass s (fun z => h₂.pair F₀ z t) 0) =
      Model.mass s (fun z => Model.timeMass G.edgeFinset (F₀ z)) 0 := by
  let f (z : s → PhasePoint) (t : I → ℝ) := h₂.pair F₀ (updateFinset 0 s z) t
  have a : Measurable (uncurry f) :=
    (h₂.pair_m m).comp ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)
  exact (lintegral_lintegral_swap a.aemeasurable).symm.trans
    (lintegral_congr fun z => h₂.joined m.of_uncurry_left)
end Slots
end Paper

end
end CoulombR3.Section3.TwoChords
