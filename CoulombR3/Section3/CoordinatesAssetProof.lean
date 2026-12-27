import CoulombR3.Section3.CoordinatesAssets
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

theorem asset_proof (t : w.Tests b₀ k) (B : ExtendedBackground) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {U : Pins.Calibration} {d M A ε : ℝ}
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (H : Full n) (i : ℕ), i ≤ w.g →
    w.Prefixes B A P → w.Selected B A ε D Z H (labels hn hc) → w.Clean B A (labels hn hc) →
    Lane P B U (w.q i) A d M →
    Assets w B A b₀ k i H hn hc := by
  filter_upwards [small_tree29 w.hk w.hd (w.hd'.trans w.hu) w.hd' k] with Z h
  intro D dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D dp)] with n small
  intro P U d M A ε hn hc H i hi pref sel cl L
  let f := labels hn hc
  obtain ⟨a,X,rfl,_,rk,_⟩ := sel
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 < P.N := by linarith [L.table.large]
  have tree : ∀ J : Full n, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ Reduction.edges J, Pins.weight B A (f e) ≤ P.N^(1+w.δ') := by
    obtain ⟨pos,nn',eq⟩ := Exterior.physical_weights pref.first nn L.table.pos f
    have mass : (fun e => Pins.weight B A (f e)) = total B A f :=
      funext fun e => omega_weight pref.first L.table.large L.table.pos (f e)
    intro J con ac sizeJ
    change (∏ e ∈ Reduction.edges J, (fun e => Pins.weight B A (f e)) e) ≤ _
    rw [mass,L.table.size]
    exact small _ (show 0 < (n:ℝ)^w.ζ by positivity) _ (fun e => (pos e).le) _ nn' eq a J con ac sizeJ
  have safe : ∀ j < 2*w.g, ¬ Pins.Powers.test B A f w.g w.α w.p.nu i j :=
    fun j hj => cl i hi j (by unfold Range.J Pins.Powers.count; omega)
  let R := w.blk X.1.sub hn hc i
  have sub : R ≤ X.1.sub.coe := deleteEdges_le _
  have low (x y : X.1.sub.verts) (a : R.Adj x y) :
      (f s(x.val,y.val)).initialScale ≤ P.N^(-(1/3:ℝ)+(w.q i).nu) :=
    ((Pins.pairs_iff ..).mp a).2.trans (Real.rpow_le_rpow_of_exponent_le np.le
      (add_le_add le_rfl (w.mono.antitone (Nat.le_succ _))))
  obtain ⟨lim,peak,hf⟩ := limits_of_selection hn hc np L.tests X _ rk R sub low
    (w.hd.trans w.hd') w.hu w.ha (w.lo i) (w.hi i) (t.2 i hi) tree safe
  refine ⟨t,hi,X.2,lim,peak,?_,X,rfl,?_⟩
  · intro e he
    refine ⟨hf e he,?_⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have l := (w.q i).hlam_lt
      norm_num at l
      exact (Real.rpow_lt_rpow_of_exponent_lt np (by
        linarith [(w.q i).hnu_lt] : (1:ℝ)/100 < 1/3-5*(w.q i).nu)).trans_le
        (L.tests.fusion _ (low x y he)).2.1
  exact proposition_2_11_reduce hn hc np L.tests X _ rk R sub low
    (w.hd.trans w.hd') w.hu w.ha (w.lo i) (w.hi i) (t.2 i hi) tree safe

end Range

end
end CoulombR3.Section3.Coordinates
