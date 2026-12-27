import NewtonI.Anchor.Scale

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}
open NewtonI.Timing NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
structure Only (P : Trial A) (J : Full A.n) (e : Edge A.n) : Prop where
  inside : key e ∈ J.edgeSet
  heavy : P.N^mu₀ ≤ P.G.w e
  other : ∀ f ∈ J.edgeSet, f ≠ key e → P.eventW f ≤ P.N^mu₁

lemma eta (bg : Background) : seedEta bg ≤ mu₁ := by
  unfold seedEta
  linarith only [Speed.tau_nu bg,nu_gap bg,nu_pos bg]

namespace Only
variable (h : Only P J e)
include h
lemma iso (s : P.Stopped) : P.G.isolated P.L e := by
  apply (P.proposition_local s).large _ (le_trans (Real.rpow_le_rpow_of_exponent_le P.one ?_) h.heavy)
  have p := P.L.hlam_lt
  norm_num [mu₀] at p ⊢
  linarith only [p]

lemma row (m : Halt P bg J) (a : i ∈ J.verts) (d : i ≠ j) (f : s(i,j) ≠ key e) :
    P.w i j ≤ P.N^mu₁ := by
  have x : P.eventW s(i,j) ≤ P.N^mu₁ := by
    by_cases g : s(i,j) ∈ J.edgeSet
    · exact h.other _ g f
    exact (le_of_not_gt fun b => m _ (.inl ⟨i,a,j,d,g,b,rfl⟩)).trans
      (Real.rpow_le_rpow_of_exponent_le P.one (eta bg))
  rw [eventW,Trial.label,edge_pair _ d] at x
  rwa [Trial.w,Mask.value _ d]

lemma incident (m : Halt P bg J) {f : Edge A.n} (a : e.Adj f) : P.G.w f ≤ P.N^mu₁ := by
  have j : J.Adj e.l e.r := SimpleGraph.Subgraph.mem_edgeSet.mp h.inside
  have k : f.l ∈ J.verts ∨ f.r ∈ J.verts := by
    rcases a.2 with (a|a)|(a|a)
    · exact .inl (a ▸ J.edge_vert j)
    · exact .inr (a ▸ J.edge_vert j)
    · exact .inl (a ▸ J.edge_vert j.symm)
    · exact .inr (a ▸ J.edge_vert j.symm)
  have d : key f ≠ key e := fun x => a.1 (key_injective x.symm)
  have v : P.w f.l f.r ≤ P.N^mu₁ := by
    rcases k with l|l
    · exact h.row m l f.ne d
    rw [Trial.w,Mask.symmetric]
    exact h.row m l f.ne.symm (by rw [Sym2.eq_swap];exact d)
  rwa [Trial.w,Mask.value _ f.ne,Edge.mk_eq] at v

lemma controlled (m : Halt P bg J) (a : Stable bg P) :
    P.P.Controlled e.l e.r (primary P.N/2) := by
  have b := P.P.controlled (P.mask a.stop) e a.beta fun _ z => h.incident m z
  have d : Prefix.loss A.n A.b P.M P.q.K (P.N^mu₁) ≤ primary P.N/2 :=
    by linarith only [a.loss,a.primary_room]
  exact fun t ht => ⟨(b t ht).1.trans d,(b t ht).2.trans d⟩

lemma truth (m : Halt P bg J) (a : Stable bg P) :
    Approx A.D.B P.N P.P.s (primary P.N) (recorded P e) := by
  simpa only [mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))] using Anchor.truth (e:=e) (h.controlled m a)
end Only

end
end NewtonI.Anchor

