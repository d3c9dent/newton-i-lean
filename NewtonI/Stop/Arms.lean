import NewtonI.Stop.Calibrate
import NewtonI.Reduce.Trees
import CoulombR3.Section3.StopPair

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open CoulombR3.Section3.Stop

lemma read (P : Trial A) : Reads P.w P.eventW :=
  fun _ _ h => (P.event_pair h).symm

lemma arms (v : P.shortArms c) : P.arms (armPower c) := by
  intro i
  apply (arms_bill i (read P) (fun e => (P.event_pos e).le) (Real.log P.N)).trans
  apply v
  intro H h
  obtain ⟨a,b,⟨j,m⟩,r⟩ := (Finset.mem_filter.mp h).2
  refine ⟨a,b,⟨⟨i,j⟩,m⟩,?_⟩
  have t := Nat.cast_le (α:=ℝ) |>.mpr r
  push_cast at t
  linarith only [t,Nat.floor_le (Real.log_nonneg P.one)]

lemma star (v : P.smallTrees k s) (hs : s ≤ 1) (hk : P.q.K ≤ k) :
    Mask.Star P.G.w P.q.K := by
  intro i S ni sz
  let X : Finset (Arm A.n) := S.image Sum.inl
  have m : IsArmFamily i X := by
    constructor
    · intro x h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have h : i ≠ j := by rintro rfl;exact ni hj
      simp [Arm.ValidFrom,Arm.vertices,Arm.Distinct,h]
    intro x h y g ne
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp g
    simpa [Arm.vertices] using (show j ≠ l from fun h => ne (congrArg _ h))
  have count : (armTree m).edgeSet.ncard = S.card := by
    rw [arms_edges,Set.ncard_coe_finset,Finset.card_biUnion (sep_links m)]
    unfold X
    rw [Finset.sum_image Sum.inl_injective.injOn]
    simp [links]
  have g : Trees P.eventW k (P.N^(1+s)) := v
  have y := g _ (connected m) (ac_of_card (connected m) (arms_card m).1)
    (by rw [count,sz];exact hk)
  rw [← arms_product m (read P)] at y
  unfold X at y
  rw [Finset.prod_image Sum.inl_injective.injOn] at y
  exact y.trans ((Real.rpow_le_rpow_of_exponent_le P.one (by linarith : 1+s ≤ 2)).trans_eq (Real.rpow_two P.N))

lemma adjacent (v : P.smallTrees 2 s) (hs : s ≤ P.L.deltaStar) :
    ∀ e f, P.G.adj e f → P.G.w e * P.G.w f ≤ P.N^(1+P.L.deltaStar) := by
  have z : Trees P.eventW 2 (P.N^(1+s)) := v
  intro e f he
  have y := P.adj.mp he
  have u₁ := e.lt
  have u₂ := f.lt
  have d : e.l = f.l → e.r ≠ f.r := fun b a => y.1 (Subtype.ext (Prod.ext b a))
  have j (e : Edge A.n) : P.G.w e = P.w e.l e.r := by
    rw [w,Mask.value _ e.ne,Edge.mk_eq]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le P.one (add_le_add_right hs 1))
  rw [j e,j f]
  have sym := P.ws
  rcases y.2 with (h|h)|(h|h)
  · rw [sym e.l,h]
    exact two_edges (read P) z le_rfl _ _ _ (by omega) (d h) (by omega)
  · rw [sym e.l,sym f.l,h]
    exact two_edges (read P) z le_rfl _ _ _ (by omega) (by omega) (by omega)
  · rw [h]
    exact two_edges (read P) z le_rfl _ _ _ (by omega) (by omega) (by omega)
  rw [sym f.l,h]
  exact two_edges (read P) z le_rfl _ _ _ (by omega) (fun m => d m h) (by omega)

end
end NewtonI.Stop

