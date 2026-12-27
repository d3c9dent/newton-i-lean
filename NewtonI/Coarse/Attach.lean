import NewtonI.Coarse.Fixed

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {U : Predict.System} {π : Ed q → Price}

theorem Fees.attach (f : Fees ch a A.n) (ha : a ≤ bg.T) (U : Predict.System)
    (b : PrefixOK P ch C₀) (m : Physical.Matches bg A A.n)
    (back : P.P.a.a = a)
    (g : LawBounds A bg (priceData A bg ch a) q tag π) :
    Chargeable (f.kit ha U) (nu bg) tag (Tree.laws π) := by
  obtain ⟨d,r⟩ := f.raw b m back
  intro e
  have h := g e
  have eq : (priceData A bg ch a).T = bg.T := m.2.1
  rw [eq] at h
  let B := f.kit ha U
  by_cases l : e ∈ tag
  · simp only [massLimit,roughLimit,l,ite_true] at h
    simp only [reduced,factor,l,ite_true]
    exact (reduce_slow (τ:=nu bg) (N:=P.N) h P.one (nu_pos bg).le
      (by linarith only [nu_short bg])).weaken B.radius r B.mass B.density
  simp only [reduced,factor,l,ite_false,inv_one,one_smul]
  refine h.weaken B.radius r ?_ ?_
  · change massLimit _ _ _ _ _ _ ≤ fixedMass ch a
    unfold massLimit
    rw [if_neg l,eq]
    split
    · exact (le_max_right ..).trans (le_max_right ..)
    · rw [Physical.Prefix.profileConst,m.2.1,m.2.2.1]
      exact (le_max_left ..).trans (le_max_right ..)
  · simp only [roughLimit,l,ite_false]
    split
    · exact f.z
    · exact d

theorem taxes_le_general (q : Branch H) (tag : Set (Ed q)) {I : Type} [Fintype I]
    {f : I → Ed q} (hf : Injective f) :
    taxes tag f ≤ taxes tag id := by
  unfold taxes
  exact Finset.card_le_card_of_injOn f
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
    hf.injOn

lemma price_mono {n k r u v : ℕ} {τ : ℝ}
    (h : u ≤ v) (hn : 1 ≤ (n:ℝ)) (hp : 0 ≤ τ) :
    price K τ n k r u ≤ price K τ n k r v := by
  unfold price
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn ?_))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast h : (u:ℝ) ≤ v)
    (by positivity)) le_rfl

end
end NewtonI.Coarse
