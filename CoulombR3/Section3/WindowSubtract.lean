import CoulombR3.Section3.WindowMain
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable (narrow : p.lamStar < mu₁/10^6)
    (double : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (cheap : Section3.weight B A f < (n:ℝ)^(-alpha0))
    (cut : removed a = some (name f))

lemma discount {x y : ℝ} (z : 1 < N) (pos : 0 < y) (hi : y ≤ N^x) (xp : 0 ≤ x) :
    N^(max 0 (-Real.logb N y))*y ≤ N^x := by
  have p := zero_lt_one.trans z
  rcases max_choice (0:ℝ) (-Real.logb N y) with h|h
  · rw [h,Real.rpow_zero,one_mul]; exact hi
  rw [h,Real.rpow_neg p.le,Real.rpow_logb p z.ne' pos,inv_mul_cancel₀ pos.ne']
  exact Real.one_le_rpow z.le xp

include vc pair cut in
lemma loss_without (F : Finset (Sym2 (Fin n))) (s : F ⊆ keptSet a) :
    ∑ j ∈ F, negContrib n (Section3.total B A (labels hn hc)) j ≤ debt r := by
  have no := kept_not_removed (off_tree vc cut)
  have sub : insert (name f) F ⊆ Reduction.edges (a.J.map H.hom) :=
    Finset.insert_subset ((Set.Finite.mem_toFinset _).mpr pair.next) (s.trans Finset.inter_subset_right)
  have y := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => negContrib_nonneg ..)).trans pair.loss
  rw [Finset.sum_insert (fun m => no (s m)),penalty_eq] at y
  exact le_of_add_le_add_left y

include num vc pair hit cut tr in
lemma no_second :
    debit B A hn hc a ≤ (n:ℝ)^(debt r) * (Section3.weight B A e)⁻¹ := by
  let w := Section3.total B A (labels hn hc)
  have z : 1 < (n:ℝ) := by linarith [tr.old,show (3:ℝ) ≤ n by exact_mod_cast hn]
  have pos : ∀ e, 0 < w e := by
    unfold w;rw [weight_id tr.pos vc.1];exact positive_request tr.pos vc.1
  have em := present_main num vc hit pair tr.pos
  let F := (keptSet a).erase (name e)
  have a₁ := (neg_product z (E₁:=F) (w:=w) (fun e _ => pos e)).trans
    (Real.rpow_le_rpow_of_exponent_le z.le (loss_without vc pair cut F (Finset.erase_subset ..)))
  change (∏ j ∈ keptSet a, (w j)⁻¹) ≤ _
  have t := (pos (name e)).le
  rw [← Finset.mul_prod_erase (keptSet a) (fun j => (w j)⁻¹) em,mul_comm,
    ←name_cost B A hn hc]
  exact mul_le_mul_of_nonneg_right a₁ (inv_nonneg.mpr t)

end
end CoulombR3.Section3.WindowTest
