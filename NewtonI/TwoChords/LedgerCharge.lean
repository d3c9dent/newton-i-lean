-- Adapted from CoulombR3/Section3/LedgerCharge.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerPrice
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

variable {φ χ ψ : (V → PhasePoint) → ℝ≥0∞}

def sugar (M : Model V) (L₁ : Scene B V) (u v : V) (d : ℝ) (P : V → PhasePoint) :=
  ENNReal.ofReal M.b * peak (B.interval) M.b d (L₁.lines P u) (L₁.lines P v)

lemma sugar_swap (M : Model V) (L₁ : Scene B V) (u v : V) (d : ℝ) :
    M.sugar L₁ u v d = M.sugar L₁ v u d := by
  funext P
  rw [sugar,peak,BTest_comm]
  rfl

def Charge (M : Model V) (L₁ : Scene B V) (S : Finset V) (φ : (V → PhasePoint) → ℝ≥0∞) :=
  φ = 1 ∨ ∃ u v d, u ≠ v ∧ 0 < d ∧ (u ∈ S ∨ v ∈ S) ∧ φ = M.sugar L₁ u v d

lemma Charge.one (M : Model V) (L₁ : Scene B V) (S : Finset V) :
    M.Charge L₁ S 1 := .inl rfl

lemma Charge.meas (h : M.Charge L₁ S φ) : Measurable φ := by
  rcases h with rfl|⟨u,v,d,_,_,_,rfl⟩
  · exact measurable_one
  have e : untilTime B B.T = B.interval :=
    inter_eq_self_of_subset_left (fun _ ht => ht.2)
  unfold sugar
  have m : Measurable (fun P =>
      peak (untilTime B B.T) M.b d (L₁.lines P u) (L₁.lines P v)) :=
    peak_m ((family L₁) u) ((family L₁) v) measurable_const
  rw [e] at m
  exact measurable_const.mul m

lemma Charge.empty (h : M.Charge L₁ ∅ φ) : φ = 1 := by
  rcases h with eq|⟨u,v,d,_,_,m,_⟩
  · exact eq
  simp at m

lemma Charge.at_vertex (h : M.Charge L₁ S φ) (x : V) :
    (M.Charge L₁ (S.erase x) φ ∧ ∀ P z₀, φ (update P x z₀) = φ P) ∨
    ∃ v d, x ≠ v ∧ 0 < d ∧ φ = M.sugar L₁ x v d := by
  rcases h with e|⟨u,v,d,n,p,m,eq⟩
  · subst φ; exact .inl ⟨Charge.one ..,fun _ _ => rfl⟩
  by_cases a : u = x
  · subst u
    exact .inr ⟨v,d,n,p,eq⟩
  by_cases b : v = x
  · subst v
    exact .inr ⟨u,d,n.symm,p,eq.trans (sugar_swap ..)⟩
  subst φ
  exact .inl ⟨.inr ⟨_,_,_,n,p,m.imp (fun i => Finset.mem_erase.mpr ⟨a,i⟩)
      (fun i => Finset.mem_erase.mpr ⟨b,i⟩),rfl⟩,
    fun _ _ => by rw [sugar,lines_ne a,lines_ne b];rfl⟩

def residual (M : Model V) (L₁ : Scene B V) (S : Finset V) (x u v : V) :
    (V → PhasePoint) → ℝ≥0∞ :=
  if u ∈ S ∨ v ∈ S then M.sugar L₁ u v (M.rad x u v) else 1

lemma residual_charge (M : Model V) (L₁ : Scene B V) (S : Finset V)
    (x : V) (n : u ≠ v) : M.Charge L₁ S (M.residual L₁ S x u v) := by
  unfold residual
  split
  · exact .inr ⟨_,_,_,n,M.rad_pos ..,by assumption,rfl⟩
  exact Charge.one ..

lemma residual_indep (M : Model V) (L₁ : Scene B V) (S : Finset V)
    (x : V) (m : u ≠ y) (n : v ≠ y) :
    M.residual L₁ S x u v (update P y z₀) = M.residual L₁ (S.erase y) x u v P := by
  simp only [residual,Finset.mem_erase,ne_eq,m,n,not_false_eq_true,true_and]
  split
  · rw [sugar,lines_ne m,lines_ne n]; rfl
  · rfl

end Model

end
end NewtonI.TwoChords
