import CoulombR3.Section3.NearSaving
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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

variable (u : Only B A hn hc (a.J.map H.hom) e)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (bm : 0 ≤ bM) (fund : Frame.Funds r B U bM l n)
  (tg : Pivot.Tight B data.field n) (source : Pivot.Contact r B A n)
  (paid : Pivot.Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)
  (m : Modest r B U bM A θ l n)

def Funded (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) :=
  (n:ℝ)^(1-mu₀) * e.initialScale^2 ≤ Section3.weight B A e

include num in
lemma buffer : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(debt r) ≤ (n:ℝ)^(1/10000-mu₀) := by
  refine pay_constant ?_ _
  have m := num.funds.2.1
  norm_num [mu₀,mu₁] at *
  linarith

lemma refund (pn : 0 < N) (x : 0 < Q)
    (inc : Q ≤ 2*M) {v : ℝ}
    (en : N^(1-mu₀)*M^2 ≤ N^v)
    (f : 4*N^ζ ≤ N^(1/10000-mu₀)) :
    N^(ζ-v)*Q^2 ≤ N^(-1+1/10000:ℝ) := by
  have p : Q^2 ≤ 4*M^2 := by nlinarith [sq_le_sq₀ x.le (x.le.trans inc) |>.mpr inc]
  have c : N^(1-mu₀)*Q^2 ≤ 4*N^v := by
    linarith only [mul_le_mul_of_nonneg_left p (Real.rpow_nonneg pn.le (1-mu₀)),en]
  calc
    _ = N^(ζ-v-(1-mu₀))*(N^(1-mu₀)*Q^2) := by
      rw [←mul_assoc,←Real.rpow_add pn,sub_add_cancel]
    _ ≤ N^(ζ-v-(1-mu₀))*(4*N^v) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = (4*N^ζ)*N^(-(1-mu₀)) := by
      rw [mul_left_comm _ (4:ℝ),←Real.rpow_add pn,mul_assoc,←Real.rpow_add pn]
      congr 2;ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ N^(-(1-mu₀)))).trans_eq
      (by rw [←Real.rpow_add pn];congr 1;ring)

include num vc u in
lemma max_one (ap : 0 < A) (p : 1 < (n:ℝ))
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ ζ) :
    inverseTree a.q a.J (Section3.total B A (labels hn hc)) ≤
      (n:ℝ)^(ζ-Real.logb n (Section3.weight B A e)) := by
  have pn := zero_lt_one.trans p
  have h := Real.rpow_logb pn p.ne' ((Real.rpow_pos_of_pos pn _).trans_le u.peak)
  refine one_edge vc ap ?_ u.mem (le_of_eq (h.trans (name_cost B A hn hc e).symm)) loss
  have b : mu₀ ≤ Real.logb n (Section3.weight B A e) := by
    by_contra! l
    exact (Real.rpow_lt_rpow_of_exponent_lt p l).not_ge (u.peak.trans_eq h.symm)
  linarith [num.high a,scales_lt,num.pos]

include num vc u in
lemma max_price (ap : 0 < A) (p : 1 < (n:ℝ))
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ debt r)
    (fin : Funded B A e) (inc : Q ≤ 2*e.initialScale) (q : 0 < Q)
    (bf : 4*(n:ℝ)^(debt r) ≤ (n:ℝ)^(1/10000-mu₀)) :
    ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ budget n Q := by
  have pn := zero_lt_one.trans p
  have h := Real.rpow_logb pn p.ne' ((Real.rpow_pos_of_pos pn _).trans_le u.peak)
  apply paid_le q
  rw [←ENNReal.ofReal_pow q.le,←ENNReal.ofReal_mul' (sq_nonneg Q)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (max_one num vc u ap p loss)
    (sq_nonneg _)).trans (refund pn q inc ((show _ ≤ _ from fin).trans_eq h.symm) bf))

end
end CoulombR3.Section3.NearAngle
