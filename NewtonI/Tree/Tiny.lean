import NewtonI.Tree.Survey

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}

def tinyScale (A : Cover.Family) :=
  Local.Edges.common (A.b^Settings.power (Physical.Prefix.profilePower A)) * A.b^21
def tinyWidth (A : Cover.Family) := stretch A * (A.S*A.b)
def tinyHeight (A : Cover.Family) := (A.n:ℝ) * tinyScale A

lemma tiny_scale (P : Trial A) : tinyScale A = P.K * A.b^21 := by
  rw [tinyScale,P.scale]

lemma tiny_h (s : P.Stopped) (h : P.P.tiny e) : (P.G.h e)⁻¹ ≤ A.b^21 := by
  change (P.G.p e / P.G.Q e)⁻¹ ≤ _
  rw [inv_div,div_le_iff₀ (P.G.pp e)]
  have hn : A.S ≤ P.G.p e * A.b^20 := by
    rw [show A.S = Pair.scale A.n from A.scale]
    exact (P.binary_track s h).lower _ (P.G.nearest e)
  exact (P.binary_Q h).trans ((mul_le_mul_of_nonneg_right hn A.bp.le).trans_eq (by ring))

lemma tiny_cost {v K h b : ℝ} (hv : 0 < v) (hk : 0 ≤ K) (hh : 0 < h)
    (lo : h⁻¹ ≤ b) :
    ENNReal.ofReal v⁻¹ * ENNReal.ofReal (K*v/h) ≤ ENNReal.ofReal (K*b) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (show v⁻¹ * (K*v/h) = K*h⁻¹ by field_simp))
    (mul_le_mul_of_nonneg_left lo hk)

lemma tiny_rate (s : P.Stopped) (h : P.P.tiny (physicalEdge P q i))
    (t : ℝ) (ht : t ∈ edgeSupport P (physicalEdge P q i)) :
    (normSignal P q i).rate t ≤ ENNReal.ofReal (tinyScale A) := by
  have k : 0 ≤ P.K := zero_le_one.trans (P.sizes s).one
  have f := P.binary_fuse h
  have b := flat_physical s ((P.proposition_local s).fusion _ f).1 ht
  rw [tiny_scale P]
  exact (mul_le_mul_right b _).trans
    (tiny_cost (P.G.ww _) k (P.G.hh _) (tiny_h s h))

def tinyPrice (A : Cover.Family) (a : ℝ) : Price where
  raw := fun _ => ENNReal.ofReal (tinyHeight A)
  bill := (slab a A.T (tinyWidth A) (tinyWidth A)).indicator
    (fun _ => ENNReal.ofReal (tinyHeight A))
  source := measurable_const
  target := measurable_const.indicator (slab_meas ..)
  fin j := by simp only [indicator]; split <;> finiteness

lemma lift_height {N D : ℝ} (n : 0 < N) :
    ENNReal.ofReal D = ENNReal.ofReal N⁻¹ * ENNReal.ofReal (N*D) := by
  rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel_left₀ n.ne']

lemma settles_tiny (c : Scheme bg h₀ p q x d) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (r : P.traceSize) (li : P.light) (o : Orientation q) (use : Set (Ed q))
    (h : P.P.tiny (physicalEdge P q i)) (back : P.P.a.a = a) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P K i
      (tinyPrice A a) (normSignal P q i) := by
  have ht := edge_horizon c.toFrame b i
  have w := (tiny_rate b.stop h _ ht).trans_eq (lift_height P.nn)
  refine ⟨w.trans (le_mul_of_one_le_left bot_le (toll_ge _)),?_⟩
  intro z hz
  have f := P.binary_fuse h
  have keep := distinguished_kept c b o f
  have fit : (lay p l q v t₀).Fits P.P.s := fun k => (b.fits b k).trans (min_le_left ..)
  have xp : 0 < stretch A := by rw [stretch_eq P]; have := P.pos_C; positivity
  have r₀ := (pin_span b.stop r li o i f ht fit use).trans
    (mul_le_mul_of_nonneg_left (P.binary_Q h) xp.le)
  have good : (v i,pinData o use v (lay p l q v t₀) P i) ∈
      slab a A.T (tinyWidth A) (tinyWidth A) := by
    refine ⟨⟨?_,ht.2.trans P.P.duration⟩,?_,?_⟩
    · rw [←back];exact (neg_le_neg (min_le_left _ _)).trans ht.1
    · simpa [FreePin.ball,tinyWidth] using (le_trans (le_add_of_nonneg_right (norm_nonneg _)) r₀)
    simpa [FreePin.ball,tinyWidth] using (le_trans (le_add_of_nonneg_left (norm_nonneg _)) r₀)
  rw [TreeVolume.charge,ite_eq_right keep,mul_one,hz.kept i (not_not.mp keep)]
  dsimp only [tinyPrice]
  rw [indicator_of_mem good]

end
end NewtonI.Tree
