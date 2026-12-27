import CoulombR3.Section3.StopHit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

open TreeVolume
variable {b β γ c : ℝ}

structure StopData (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (M₀ : ℕ) (y : State n) (hn : 3 ≤ n) {P : GroupSystem n} (hc : P.cls = fun _ => 0) : Prop where
  sys : IsOrbit B y P.t₁ P
  pos : 0 < P.t₁
  prep : Prepared r B A D Z M₀ hn hc
  high : StrictTop r B A D Z (labels hn hc)
  earlier : ∀ t ∈ Ico 0 P.t₁, ¬fires r B A D Z hn hc t
  terminal : P.t₁ = B.T ∨ equal r B A D Z hn hc ∨ alert r B A hn hc

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

lemma earlier_money (d : t ≤ s) (f : Sym2 (Fin n) → LocalEdge P) :
    money B A (fun i => l.part m (f i)) t = money B A f t := by
  funext i
  have u := l.earlier_W m d (f i) univ
  simpa only [money,prefixW,Wt,PrefixMass.mass,inter_univ] using u

lemma earlier_blocks (d : t ≤ s) (f : Sym2 (Fin n) → LocalEdge P) :
    blocks B A l.size3 (fun i => l.part m (f i)) t = blocks B A l.size3 f t :=
  funext fun i => funext fun _ => l.earlier_W m d (f i) _

lemma past_quantile (d : t ≤ s) (e : LocalEdge P) :
    edgeQ (l.part m e) B.T B.Tbar A t = edgeQ e B.T B.Tbar A t := by
  funext p
  have a := l.distribution e
  have b := (l.sliced m).distribution (l.part m e)
  obtain ⟨ha,ea⟩ := a.spec t p
  obtain ⟨hb,eb⟩ := b.spec t p
  have u : edgeQ (l.part m e) B.T B.Tbar A t p ∈ Icc
      (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁ := ⟨hb.1,hb.2.trans m.2⟩
  apply a.strict.injOn u ha
  exact (l.cdf_slice m e hb.2).symm.trans
    (eb.trans ((congrArg (_ * ·) (l.cdf_slice m e d)).trans ea.symm))

lemma previous (d : t ≤ s) :
    fires r B A D₀ Z l.size3 (l.sliced m).one t ↔ fires r B A D₀ Z l.size3 l.one t := by
  let f := labels l.size3 l.one
  let g := labels l.size3 (l.sliced m).one
  have u : money B A g t = money B A f t := l.earlier_money m d f
  have v : blocks B A l.size3 g t = blocks B A l.size3 f t := l.earlier_blocks m d f
  have w : quantAt B A g t = quantAt B A f t := by
    funext i
    exact l.past_quantile m d (f i)
  change (rankHit r B A D₀ Z l.size3 (l.sliced m).one t ∨
    loops r B A g t ∨ localHit r B A (l.slice m) t) ↔
    rankHit r B A D₀ Z l.size3 l.one t ∨ loops r B A f t ∨ localHit r B A P t
  refine or_congr ?_ (or_congr ?_ ?_)
  · change (∃ k ∈ Finset.range (r.R+1), boundAt r n k ≤ sumAt r B A D₀ Z l.size3 g k t) ↔
      ∃ k ∈ Finset.range (r.R+1), boundAt r n k ≤ sumAt r B A D₀ Z l.size3 f k t
    unfold sumAt listPrice
    rw [u,v]; rfl
  · unfold loops loopAt; rw [u,w]
  exact exists_congr fun _ => and_congr_right fun _ => l.local_slice m d _
end Track

end
end CoulombR3.Section3.Stop
