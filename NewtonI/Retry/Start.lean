import NewtonI.Retry.Chord

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

lemma two_loss {a : ℝ} (ha : 0 < a)
    (he : P.N^(-a) ≤ P.eventW e₀) (hf : 1 ≤ P.eventW f)
    (two : Reduction.edges I = {e₀,f}) : Reduction.loss P.N P.eventW I ≤ a := by
  have d : P.N^(-a) ≤ P.eventW f :=
    (Real.rpow_le_one_of_one_le_of_nonpos P.one (neg_nonpos.mpr ha.le)).trans hf
  have h : ((Reduction.edges I).filter fun x => P.eventW x < 1).card ≤ 1 := by
    rw [two]
    exact le_trans (Finset.card_le_card (show _ ⊆ ({e₀} : Finset _) from by
      intro i hi; simp at hi ⊢; grind)) (by simp)
  simpa [Reduction.loss] using sparse_loss P.G.N_one ha.le (Reduction.edges I) (w:=P.eventW)
    (fun i hi => by rw [two] at hi; simp at hi; grind) h

lemma debt (h : Seed.Grown P bg I J) (v : Reduction.loss P.N P.eventW I ≤ (testParams bg).a) :
    Reduction.loss P.N P.eventW J ≤ toll bg := by
  have m := h.ended.2.2.2.2.2
  have d : 1 ≤ ((Gcut bg:ℝ)+1)^3 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  unfold toll negativeAllowance
  linarith only [m,v,alpha_pos bg,le_mul_of_one_le_left (alpha_pos bg).le d]

lemma active (s : Stop.Usable P ch C₀ C) (ad : e.Adj f₁) (ret : Returns P e f₁)
    (h : Real.log P.N ≤ P.N^((testParams bg).a/2)) :
    P.N^(-(testParams bg).a) ≤ P.G.w e ∧ P.N^(heavy bg) ≤ P.G.w f₁ ∧
      P.G.w e ≤ threshold P.N := by
  have eq : P.L = testParams bg := by rw [Trial.L,s.choice];rfl
  have p := (P.G.extra e).star_le
  have hstar : P.G.star e ≤ Real.log P.N * P.G.w e := p
  refine ⟨?_,by rw [←eq] at h; unfold heavy;rw [←eq];exact ret.1,?_⟩
  · apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.nn ((testParams bg).a/2))
    rw [←Real.rpow_add P.nn,show (testParams bg).a/2 + -(testParams bg).a = -P.L.a/2 by rw [eq];ring]
    exact (ret.2.1.trans hstar).trans (mul_le_mul_of_nonneg_right h (P.G.ww e).le)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos P.nn (1-3*P.L.sigma))
  have w := s.stop.tests.tree e f₁ (P.adj.mpr ad)
  rw [threshold,←Real.rpow_add P.nn]
  exact ((mul_le_mul_of_nonneg_left ret.1 (P.G.ww e).le).trans w).trans
    (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [P.L.deltaStar_le_sigma,(VelocityTest.high_sigma P.L).2]))

lemma started (s : Stop.Usable P ch C₀ C) (ad : e.Adj f₁) (ret : Returns P e f₁)
    (h : Real.log P.N ≤ P.N^((testParams bg).a/2)) :
    ∃ I : Full A.n, InitialGraph P bg I ∧ Reduction.edges I = {key e,key f₁} ∧
      Reduction.loss P.N P.eventW I ≤ (testParams bg).a ∧
      P.N^(heavy bg) ≤ P.eventW (key f₁) ∧ P.G.w e ≤ threshold P.N := by
  have a : Adjacent P bg e f₁ := ⟨ad,.inl (local_split.mpr (.inr (.inr (.inl ret))))⟩
  obtain ⟨I,c,r⟩ := a.start
  obtain ⟨i,k,f⟩ := active s ad ret h
  have y : P.N^(heavy bg) ≤ P.eventW (key f₁) := by rw [Singles.edge_weight];exact k
  refine ⟨I,c,r,two_loss (testParams bg).a_pos ?_ ?_ r,y,f⟩
  · rw [Singles.edge_weight];exact i
  exact (Real.one_le_rpow P.one (by linarith only [peak bg] : 0 ≤ heavy bg)).trans y


end
end NewtonI.Retry
