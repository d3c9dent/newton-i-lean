import NewtonI.Fan.Counting

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

variable {m K : ℕ} {walk : Fin m → FanWalk n} {w : Fin n → Fin n → ℝ}
    {i j : Fin n} {e : Entry B n} {z : Fin n → PhasePoint}

def mild (w : Fin n → Fin n → ℝ) (i : Fin n) := ∀ j, j ≠ i → w i j ≤ (n:ℝ)^beta0
def internal (w : Fin n → Fin n → ℝ) (W : FanWalk n) :=
  ∀ a, W.IsInternal a → mild w (W.vert a)

structure Family (w : Fin n → Fin n → ℝ) (i j : Fin n) (walk : Fin m → FanWalk n) : Prop where
  ends : ∀ k, (walk k).vert 0 = i ∧ (walk k).vert (Fin.last (walk k).nEdge) = j
  cycle : i = j → ∀ k, 3 ≤ (walk k).nEdge
  apart : ∀ k l, k ≠ l → ∀ a, (walk k).IsInternal a →
    ∀ b, (walk l).IsInternal b → (walk k).vert a ≠ (walk l).vert b
  present : ∀ k (a : Fin (walk k).nEdge), (n:ℝ)^(-alpha0) ≤
    w ((walk k).vert a.castSucc) ((walk k).vert a.succ)

def Bound (w : Fin n → Fin n → ℝ) (M : ℕ) :=
  ∀ {m : ℕ} {i j : Fin n} {walk : Fin m → FanWalk n}, Family w i j walk → m ≤ M

lemma accept (W : FanWalk n) (hv : e.separate ∨ 3 ≤ W.nEdge)
    (ht : (fun l : W.sampleLabels => z l.1) ∈
      W.pull_hitTest B.toNewtonBackground e.time (fanScale n) e.left e.right) :
    accepts e (FanCandidate.ofWalk W) z := by
  let a := FanCandidate.ofWalk W
  have hc : W.code = a.walk.code := (FanCandidate.walk_code a).symm
  have he : e.valid a := hv.imp_right (fun h => h.trans (FanWalk.nEdge_eq_of_code_eq hc).le)
  change (fun l : a.walk.sampleLabels => z l.1) ∈ test e a
  rw [test,ite_eq_left he]
  exact FanWalk.pull_hitTest_of_code_eq hc _ _ _ _ _ z ht

lemma family_bound (hn : 1 < (n:ℝ)) (hw : ∀ i j, w i j = w j i)
    (ht : FanExtendedTree w hw ((n:ℝ)^(2:ℝ)))
    (f : Family w i j walk) (he : EmptyTuple K e z)
    (ha : ∀ k, internal w (walk k) → accepts e (FanCandidate.ofWalk (walk k)) z) :
    m ≤ fanM0_80 K := by
  let ord := Finset.univ.filter (fun k => internal w (walk k))
  let exc := Finset.univ.filter (fun k => ¬internal w (walk k))
  have hp : m = exc.card + ord.card := by
    rw [add_comm]
    simpa [ord,exc] using (Finset.card_filter_add_card_filter_not
      (s:=Finset.univ) (fun k => internal w (walk k))).symm
  have hx : exc.card ≤ m0-1 := by
    by_cases h : exc.card = 0
    · omega
    have hp : 0 < exc.card := Nat.pos_of_ne_zero h
    let a := exc.equivFin.symm
    refine fan_exceptional_family_card_le hp w hw hn (fun k => walk (a k).1)
      (fun _ => (f.ends _).1.trans (f.ends _).1.symm)
      (fun _ => (f.ends _).2.trans (f.ends _).2.symm)
      (fun _ _ h => f.apart _ _ (fun eq => h (a.injective (Subtype.ext eq))))
      (fun _ => f.present _) ?_ ht
    intro k
    have hh := (Finset.mem_filter.mp (a k).2).2
    unfold internal mild at hh
    push Not at hh
    exact hh
  have ho : ord.card < fanCount80 K := by
    by_contra! h
    let a := (Fin.castLEEmb h).trans ord.equivFin.symm.toEmbedding
    refine he ⟨fun k => FanCandidate.ofWalk (walk (a k).1),?_,fun k =>
      ha _ (Finset.mem_filter.mp (a k).2).2⟩
    intro k l hne
    rw [FanCandidate.sampleLabels_ofWalk,FanCandidate.sampleLabels_ofWalk,Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp hb
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hb'
    exact f.apart _ _ (fun eq => hne (a.injective (Subtype.ext eq))) u (Finset.mem_filter.mp hu).2
      v (Finset.mem_filter.mp hv).2 (hu'.trans hv'.symm)
  exact hp.le.trans (fan_paths_le_80 _ _ _ hx ho)


end
end NewtonI.Fan
