import CoulombR3.Section3.PinsLoops
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams}
  {A d M : ℝ} {e : LocalEdge P}

variable {g k b : ℕ} {ν : ℕ → ℝ}
  {F : Finset (Sym2 (Fin n))} {H : Full n}
  {f : Sym2 (Fin n) → LocalEdge P}

def loopSupport (H : Full n) (k : ℕ) :=
  (shortLoops H.coe k).image (Sym2.map (Subtype.val : H.verts → Fin n))

lemma loopSupport_bound {m : ℕ} (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (rk : stampedRank F X.1 < g) (k : ℕ) : (loopSupport X.1.sub k).card ≤ g*k := by
  refine Finset.card_image_le.trans ((shortLoops_card _ k).trans (Nat.mul_le_mul_right _ ?_))
  have hc : X.1.sub.coe.Connected := (show X.1.sub.Connected from X.2).coe
  unfold graphNullity
  rw [card_connectedComponent_eq_one_iff.mpr hc,coe_edgeSet_ncard,Nat.card_coe_set_eq]
  unfold stampedRank edgeCount vertexCount at rk
  omega

structure Request (n : ℕ) where
  slot : ℕ
  prescribed : Finset (Sym2 (Fin n))
  target : Sym2 (Fin n) → Set ℝ
  sync : Set (Sym2 (Fin n))

def weak (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (e : LocalEdge P) :=
  ¬ e.IsolatedAtSpeed B.toVlasovBackground u.ε ∧ (e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2)

def governed (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ) (r : Request n)
    (j : Sym2 (Fin n)) :=
  j ∈ r.sync ∧ j ∈ loopSupport H k ∧ weak B u p (f j)

def Valid (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (A : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (g k b : ℕ)
    (ν : ℕ → ℝ) (r : Request n) :=
  r.slot ≤ g ∧ Gap H (fun j => (f j).initialScale) P.N ν r.slot ∧
  r.prescribed.card ≤ b ∧ ∀ j ∈ H.edgeSet, j ∈ r.prescribed →
    MeasurableSet (r.target j) ∧ weight B A (f j) / 20 ≤ (lawOf B A (f j)).real (r.target j) ∧
    (governed B u p f H k r j → r.target j ⊆ mid B A (f j))

def cut (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (A M : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ)
    (ν : ℕ → ℝ) (r : Request n) (j : Sym2 (Fin n)) :=
  restricted B u A M (f j) (ν r.slot) (j ∈ r.prescribed)
    (governed B u p f H k r j) (r.target j)

def shifts (g k b : ℕ) := b+g*k+g

theorem narrow (t : Timetable P B u p A d M)
    {v : ℝ} (hv : d ≤ v)
    (sc : P.N^(-(1/3:ℝ)+v) ≤ e.initialScale)
    (h : centred B u A e)
    (strong : P.N^(7/10:ℝ) < weight B A e ∨ P.N^(-(v/1000)) ≤ u.angle B e)
    {x y : ℝ} (hx : x ∉ exceptions B u p A d e) (hy : y ∉ exceptions B u p A d e) :
    |y-x| < blockLen B.T P.N := by
  obtain ⟨F,eq⟩ := (t.peak e).mpr h.1
  have q := (u.peak_fits eq).1
  have hw : u.width B e ≤ P.N^(-(2*v)) := by
    simp only [Calibration.width,eq,Option.elim_some]
    rw [← q] at sc
    apply tight_width (by linarith [t.large]) F.p_pos F.hQ sc
      (show v/1000 ≤ v by linarith [t.decay])
    rcases strong with w|ang
    · left
      simpa only [Calibration.radiusAt,eq,Option.elim_some,← q] using t.high e w
    right
    simpa only [Calibration.angle,Calibration.radiusAt,eq,Option.elim_some,← q] using ang
  have h₁ := (accepted B u p A d e hx).2.2.1 h
  have h₂ := (accepted B u p A d e hy).2.2.1 h
  unfold centralBand at h₁ h₂
  simp only [mem_ofPred_eq] at h₁ h₂
  have z := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg P.hN.le d)
  exact lt_of_le_of_lt (by linarith [abs_sub_le y (u.centre B e) x,abs_sub_comm x (u.centre B e)])
    (t.bin v hv)


end
end CoulombR3.Section3.Pins
