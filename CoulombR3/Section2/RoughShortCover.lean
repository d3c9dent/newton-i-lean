import CoulombR3.Section2.RoughShortHardBranches
import CoulombR3.Section2.RoughShortSelection

open Set MeasureTheory
open scoped BigOperators ENNReal
open CoulombR3.Section1

namespace CoulombR3.Section2

/-- The active pin either ends its branch or is followed by a single,
near-witness terminal pin. -/
def RoughShortLast {n : ℕ} (τ : Fin n → ℝ) (δ t : ℝ) (i : Fin n) : Prop :=
  δ^3 < |τ i - t| ∧ (i.val+1 = n ∨ ∃ j : Fin n,
    j.val = i.val+1 ∧ j.val+1 = n ∧ |τ j-t| ≤ δ^3 ∧ δ ≤ |τ i-τ j|)

set_option maxHeartbeats 1400000 in
/-- An active pin can be chosen ordinary or with a predecessor on its
branch. If the sole eligible hard pin were the first, there would be
just two pins. The close witness and the near-pin estimate then
contradict the hard separation restriction. -/
theorem rough_short_active_cover
    (n : Fin 2 → ℕ) (τ : (k : Fin 2) → Fin (n k) → ℝ)
    (hard : (Σ k, Fin (n k)) → Prop)
    (z : (k : Fin 2) → Fin (n k+1) → R3)
    {δ t η P C : ℝ}
    (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hC : 0 ≤ C)
    (hsize : C * (P+η) + η < δ * (δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hSep : ∀ i j : Σ k, Fin (n k), i ≠ j → δ ≤ |τ i.1 i.2 - τ j.1 j.2|)
    (hHard : ∀ i j, hard i → hard j → i = j)
    (hjoin : z 0 0 = z 1 0)
    (hClose : ‖z 0 (Fin.last (n 0)) - z 1 (Fin.last (n 1))‖ ≤ η)
    (hNear : ∀ k (i : Fin (n k)), |τ k i - t| ≤ δ^3 →
      ‖z k i.succ - z k i.castSucc‖ ≤ P)
    (hGap : ∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
      δ * |τ k i - t| ≤ C * ‖z k i.succ - z k i.castSucc‖ + η) :
    ∃ (k : Fin 2) (i : Fin (n k)), RoughShortLast (τ k) δ t i ∧ (¬ hard ⟨k,i⟩ ∨ 0 < i.val) := by
  classical
  let J := Σ k, Fin (n k)
  change 2 ≤ Fintype.card J at hcard
  have hnear_eq (u v : J) (hu : |τ u.1 u.2 - t| ≤ δ^3) (hv : |τ v.1 v.2 - t| ≤ δ^3) :
      u = v :=
    rough_short_at_most_one_near Finset.univ (fun i : J => τ i.1 i.2) hδ3
      (fun a _ b _ => hSep a b) (Finset.mem_univ u) (Finset.mem_univ v) hu hv
  have hex : ∃ j : J, δ^3 < |τ j.1 j.2-t| := by
    by_contra! h
    obtain ⟨u,_,v,_,hne⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ : Finset J).card by rwa [Finset.card_univ])
    exact hne (hnear_eq u v (h u) (h v))
  by_contra! hn
  have hat (k : Fin 2) (i : Fin (n k)) (hi : RoughShortLast (τ k) δ t i) :
      hard ⟨k,i⟩ ∧ i.val = 0 := by
    have hh := hn k i hi
    exact ⟨hh.1, Nat.eq_zero_of_le_zero hh.2⟩
  obtain ⟨⟨k₀,i₀⟩,hi₀⟩ := hex
  obtain ⟨i,hi,hi'⟩ := rough_short_last_active (τ k₀) hδ3
    (fun i j hij => hSep ⟨k₀,i⟩ ⟨k₀,j⟩ (fun hh => hij (Sigma.mk.inj_iff.mp hh).2.eq)) ⟨i₀,hi₀⟩
  have ⟨hiH,hiZ⟩ := hat k₀ i ⟨hi,hi'⟩
  let e : J := ⟨k₀,i⟩
  have hquiet (u : J) (hu : u ≠ e) : |τ u.1 u.2-t| ≤ δ^3 := by
    rcases u with ⟨b,j⟩
    by_cases hb : b = k₀
    · subst b
      have hj : i.val < j.val := by
        by_contra! h
        have he : j = i := Fin.ext (by omega)
        exact hu (by subst j; rfl)
      rcases hi' with h | ⟨r,hr,hr',hne,_⟩
      · omega
      · have hjr : j = r := Fin.ext (by omega)
        rwa [hjr]
    · by_contra! hh
      obtain ⟨l,hl,hl'⟩ := rough_short_last_active (τ b) hδ3
        (fun i j hij => hSep ⟨b,i⟩ ⟨b,j⟩ (fun hh => hij (Sigma.mk.inj_iff.mp hh).2.eq)) ⟨j,hh⟩
      exact hb (congrArg Sigma.fst (hHard ⟨b,l⟩ e (hat b l ⟨hl,hl'⟩).1 hiH))
  obtain ⟨f,hf⟩ : ∃ f : J, f ≠ e := by
    obtain ⟨a,_,b,_,hab⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ : Finset J).card by rwa [Finset.card_univ])
    by_cases he : a = e
    · exact ⟨b,fun hb => hab (he.trans hb.symm)⟩
    · exact ⟨a,he⟩
  have hle : Fintype.card J ≤ 2 := by
    have hs : (Finset.univ : Finset J) ⊆ {e,f} := by
      intro u _
      by_cases hu : u = e
      · simp [hu]
      · have hh := hnear_eq u f (hquiet u hu) (hquiet f hf)
        simp [hh]
    have hs' := Finset.card_le_card hs
    exact hs'.trans (by simp [hf,Ne.symm hf])
  have hn2 : n 0 + n 1 = 2 := by
    have heq : Fintype.card J = n 0 + n 1 := by simp [J,Fintype.card_sigma,Fin.sum_univ_two]
    omega
  have hfar : δ - δ^3 ≤ |τ k₀ i-t| := by
    have h := hSep e f hf.symm
    have ht := hquiet f hf
    have hh : |τ e.1 e.2 - τ f.1 f.2| ≤ |τ e.1 e.2-t| + |τ f.1 f.2-t| := by
      calc
        _ = |(τ e.1 e.2-t) + (t-τ f.1 f.2)| := by congr 1; ring
        _ ≤ |τ e.1 e.2-t| + |t-τ f.1 f.2| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm t (τ f.1 f.2)]
    change δ - δ^3 ≤ |τ e.1 e.2-t|
    linarith
  suffices hg : ‖z k₀ i.succ - z k₀ i.castSucc‖ ≤ P+η by
    have h := hGap k₀ i hiH
    have h' := mul_le_mul_of_nonneg_left hg hC
    have h'' := mul_le_mul_of_nonneg_left hfar hδ.le
    linarith
  have htriangle (a b c : R3) : ‖a-b‖ ≤ ‖a-c‖ + ‖c-b‖ := by
    rw [show a-b = (a-c)+(c-b) by abel]
    exact norm_add_le _ _
  have hzlast (b : Fin 2) (hb : n b = 0) : z b (Fin.last (n b)) = z b 0 := by
    congr 1
    exact Fin.ext (by simpa using hb)
  have h1 (b : Fin 2) (hb : n b = 1) (l : Fin (n b)) : l.succ = Fin.last (n b) :=
    Fin.ext (by have := l.isLt; simp; omega)
  have hiCast : i.castSucc = 0 := Fin.ext hiZ
  have hn0 : 0 < n k₀ := i.isLt.pos
  have hsplit : k₀ = 0 ∨ k₀ = 1 := Fin.eq_zero_or_eq_succ (n := 1) k₀ |>.imp id
    (fun ⟨j,hj⟩ => hj.trans (congrArg Fin.succ (Subsingleton.elim j 0)))
  by_cases hk : n k₀ = 2 <;> rcases hsplit with rfl | rfl
  · have h0 : n 1 = 0 := by omega
    let r : Fin (n 0) := ⟨1,by omega⟩
    have hnr : (⟨0,r⟩ : J) ≠ e := by
      change (⟨0,r⟩ : J) ≠ ⟨0,i⟩
      intro hh
      have hri : r = i := (Sigma.mk.inj_iff.mp hh).2.eq
      have hr := congrArg Fin.val hri
      change 1 = i.val at hr
      omega
    have hh := hNear 0 r (hquiet ⟨0,r⟩ hnr)
    have hr1 : r.castSucc = i.succ := Fin.ext (by simp [r,hiZ])
    have hr2 : r.succ = Fin.last (n 0) := Fin.ext (by simp [r,hk])
    rw [hr1,hr2] at hh
    rw [hiCast]
    have hc := hClose
    rw [hzlast 1 h0,← hjoin] at hc
    have h := htriangle (z 0 i.succ) (z 0 0) (z 0 (Fin.last (n 0)))
    rw [norm_sub_rev (z 0 (Fin.last (n 0))) (z 0 i.succ)] at hh
    linarith
  · have h0 : n 0 = 0 := by omega
    let r : Fin (n 1) := ⟨1,by omega⟩
    have hnr : (⟨1,r⟩ : J) ≠ e := by
      change (⟨1,r⟩ : J) ≠ ⟨1,i⟩
      intro hh
      have hri : r = i := (Sigma.mk.inj_iff.mp hh).2.eq
      have hr := congrArg Fin.val hri
      change 1 = i.val at hr
      omega
    have hh := hNear 1 r (hquiet ⟨1,r⟩ hnr)
    have hr1 : r.castSucc = i.succ := Fin.ext (by simp [r,hiZ])
    have hr2 : r.succ = Fin.last (n 1) := Fin.ext (by simp [r,hk])
    rw [hr1,hr2] at hh
    rw [hiCast]
    have hc := hClose
    rw [hzlast 0 h0,hjoin,norm_sub_rev] at hc
    have h := htriangle (z 1 i.succ) (z 1 0) (z 1 (Fin.last (n 1)))
    rw [norm_sub_rev (z 1 (Fin.last (n 1))) (z 1 i.succ)] at hh
    linarith
  · have h01 : n 0 = 1 := by omega
    have h11 : n 1 = 1 := by omega
    let r : Fin (n 1) := ⟨0,by omega⟩
    have hnr : (⟨1,r⟩ : J) ≠ e := by
      intro hh
      have h := congrArg Sigma.fst hh
      change (1 : Fin 2) = 0 at h
      exact (by decide : (1 : Fin 2) ≠ 0) h
    have hh := hNear 1 r (hquiet ⟨1,r⟩ hnr)
    rw [h1 1 h11 r, show r.castSucc = 0 from Fin.ext rfl,← hjoin] at hh
    rw [hiCast,h1 0 h01 i]
    linarith [htriangle (z 0 (Fin.last (n 0))) (z 0 0) (z 1 (Fin.last (n 1)))]
  · have h01 : n 0 = 1 := by omega
    have h11 : n 1 = 1 := by omega
    let r : Fin (n 0) := ⟨0,by omega⟩
    have hnr : (⟨0,r⟩ : J) ≠ e := by
      intro hh
      have h := congrArg Sigma.fst hh
      change (0 : Fin 2) = 1 at h
      exact (by decide : (0 : Fin 2) ≠ 1) h
    have hh := hNear 0 r (hquiet ⟨0,r⟩ hnr)
    rw [h1 0 h01 r, show r.castSucc = 0 from Fin.ext rfl,hjoin] at hh
    rw [hiCast,h1 1 h11 i]
    have hc := hClose
    rw [norm_sub_rev] at hc
    linarith [htriangle (z 1 (Fin.last (n 1))) (z 1 0) (z 0 (Fin.last (n 0)))]

/-- The observation before any final return is either the witness
itself or the time of the sole terminal successor. -/
def RoughShortStop {n : ℕ} (τ : Fin n → ℝ) (δ t : ℝ) (i : Fin n) (b : ℝ) : Prop :=
  (i.val+1 = n ∧ b = t) ∨ ∃ j : Fin n,
    j.val = i.val+1 ∧ j.val+1 = n ∧ b = τ j ∧ |b-t| ≤ δ^3 ∧ δ ≤ |τ i-b|

theorem rough_short_stop_of_last {n : ℕ} {τ : Fin n → ℝ} {δ t : ℝ} {i : Fin n}
    (hi : RoughShortLast τ δ t i) :
    ∃ b, RoughShortStop τ δ t i b := by
  rcases hi.2 with h | ⟨j,hj,hl,hnear,hsep⟩
  · exact ⟨t,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨τ j,Or.inr ⟨j,hj,hl,rfl,hnear,hsep⟩⟩

/-- The four possibilities for the active pin, before splitting the
terminal and successor cases. The two same-side cases carry the sign
of the corrected hard kick. -/
def RoughShortRoute {n : ℕ} (τ : Fin n → ℝ) (hard : Fin n → Prop) (i : Fin n)
    (b : ℝ) (route : Fin 4) : Prop :=
  if route = 0 then ¬ hard i else
  hard i ∧ ∃ j : Fin n, j.val+1 = i.val ∧ ¬ hard j ∧
    if route = 1 then τ i ∈ uIcc (τ j) b
    else if route = 2 then τ i < τ j ∧ τ i < b
    else τ j < τ i ∧ b < τ i

theorem rough_short_route_of_active {n : ℕ} {τ : Fin n → ℝ} {hard : Fin n → Prop}
    (hHard : ∀ i j, hard i → hard j → i = j)
    {i : Fin n} {b : ℝ} (hi : ¬ hard i ∨ 0 < i.val) :
    ∃ r : Fin 4, RoughShortRoute τ hard i b r := by
  classical
  by_cases ho : hard i
  · have hi' := hi.resolve_left (not_not.mpr ho)
    let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.val+1 = i.val := Nat.sub_add_cancel hi'
    have hOrd : ¬ hard j := by
      intro hh
      have eq := congrArg Fin.val (hHard j i hh ho)
      omega
    by_cases hm : τ i ∈ uIcc (τ j) b
    · exact ⟨1,by simpa [RoughShortRoute] using And.intro ho (Exists.intro j ⟨hj,hOrd,hm⟩)⟩
    · rw [mem_uIcc] at hm
      by_cases hh : τ i < τ j
      · have hv : τ i < b := lt_of_not_ge (fun hb => hm (Or.inr ⟨hb,hh.le⟩))
        exact ⟨2,by simpa [RoughShortRoute] using And.intro ho (Exists.intro j ⟨hj,hOrd,hh,hv⟩)⟩
      · have hv : b < τ i := lt_of_not_ge (fun hb => hm (Or.inl ⟨le_of_not_gt hh,hb⟩))
        have hu : τ j < τ i := lt_of_not_ge (fun hj => hm (Or.inr ⟨hv.le,hj⟩))
        exact ⟨3,by simpa [RoughShortRoute] using And.intro ho (Exists.intro j ⟨hj,hOrd,hu,hv⟩)⟩
  · exact ⟨0,by simpa [RoughShortRoute] using ho⟩

set_option maxHeartbeats 1000000 in
/-- Cover and bound the single short-cycle event by the excluded pins
and the four analytic routes on the actual two branches. The local
bounds are on the same retained event, including the witnessing time. -/
theorem rough_short_cycle_volume {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : Fin 2 → ℕ) (τ : Ω → (k : Fin 2) → Fin (n k) → ℝ)
    (hard : (Σ k, Fin (n k)) → Prop)
    (Z : Ω → ℝ → (k : Fin 2) → Fin (n k+1) → R3)
    {δ η P C : ℝ} (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hC : 0 ≤ C)
    (hsize : C*(P+η)+η < δ*(δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hHard : ∀ i j, hard i → hard j → i = j)
    (E bad : Set Ω) (witness : Ω → ℝ → Prop)
    (hSep : ∀ x ∈ E, x ∉ bad →
      ∀ i j : Σ k, Fin (n k), i ≠ j → δ ≤ |τ x i.1 i.2 - τ x j.1 j.2|)
    (hWitness : ∀ x ∈ E, x ∉ bad → ∃ t, witness x t)
    (hData : ∀ x ∈ E, x ∉ bad → ∀ t, witness x t →
      Z x t 0 0 = Z x t 1 0 ∧
      ‖Z x t 0 (Fin.last (n 0)) - Z x t 1 (Fin.last (n 1))‖ ≤ η ∧
      (∀ k (i : Fin (n k)), |τ x k i-t| ≤ δ^3 →
        ‖Z x t k i.succ - Z x t k i.castSucc‖ ≤ P) ∧
      ∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
        δ * |τ x k i-t| ≤ C * ‖Z x t k i.succ - Z x t k i.castSucc‖ + η)
    (Bbad : ℝ≥0∞) (cost : (Σ k, Fin (n k)) → Fin 4 → ℝ≥0∞)
    (hBad : μ bad ≤ Bbad)
    (hCase : ∀ (i : Σ k, Fin (n k)) (r : Fin 4), μ {x | x ∈ E ∧ x ∉ bad ∧
      ∃ t b, witness x t ∧ δ^3 < |τ x i.1 i.2-t| ∧
        RoughShortStop (τ x i.1) δ t i.2 b ∧
        RoughShortRoute (τ x i.1) (fun j => hard ⟨i.1,j⟩) i.2 b r} ≤ cost i r) :
    μ E ≤ Bbad + ∑ i, ∑ r, cost i r := by
  classical
  let test (i : Σ k, Fin (n k)) (r : Fin 4) := {x | x ∈ E ∧ x ∉ bad ∧
    ∃ t b, witness x t ∧ δ^3 < |τ x i.1 i.2-t| ∧
      RoughShortStop (τ x i.1) δ t i.2 b ∧
      RoughShortRoute (τ x i.1) (fun j => hard ⟨i.1,j⟩) i.2 b r}
  have hCover : E ⊆ bad ∪ ⋃ i, ⋃ r, test i r := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inl hb
    · obtain ⟨t,ht⟩ := hWitness x hx hb
      obtain ⟨hj,hc,hn,hg⟩ := hData x hx hb t ht
      obtain ⟨k,i,hl,ha⟩ := rough_short_active_cover n (τ x) hard (Z x t)
        hδ hδ3 hC hsize hcard (hSep x hx hb) hHard hj hc hn hg
      obtain ⟨b,hb'⟩ := rough_short_stop_of_last hl
      obtain ⟨r,hr⟩ := rough_short_route_of_active (τ := τ x k) (b := b)
        (fun i j hi hj => (Sigma.mk.inj_iff.mp (hHard ⟨k,i⟩ ⟨k,j⟩ hi hj)).2.eq) ha
      exact Or.inr (mem_iUnion.mpr ⟨⟨k,i⟩,mem_iUnion.mpr ⟨r,hx,hb,t,b,ht,hl.1,hb',hr⟩⟩)
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add hBad ?_))
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun r _ => hCase i r)

set_option maxHeartbeats 1200000 in
/-- Combine bounded conditional pin tests in the original product.
The hard monotone route can charge its ordinary predecessor, while
the other routes can charge the active pin itself. -/
theorem rough_short_cycle_original_volume {V : Type*} [Fintype V] [DecidableEq V]
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (n : Fin 2 → ℕ) (τ : (V → RoughPin) → (k : Fin 2) → Fin (n k) → ℝ)
    (hard : (Σ k, Fin (n k)) → Prop)
    (Z : (V → RoughPin) → ℝ → (k : Fin 2) → Fin (n k+1) → R3)
    {δ η P C : ℝ} (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hC : 0 ≤ C)
    (hsize : C*(P+η)+η < δ*(δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hHard : ∀ i j, hard i → hard j → i = j)
    (E bad : Set (V → RoughPin)) (witness : (V → RoughPin) → ℝ → Prop)
    (hSep : ∀ x ∈ E, x ∉ bad →
      ∀ i j : Σ k, Fin (n k), i ≠ j → δ ≤ |τ x i.1 i.2 - τ x j.1 j.2|)
    (hWitness : ∀ x ∈ E, x ∉ bad → ∃ t, witness x t)
    (hData : ∀ x ∈ E, x ∉ bad → ∀ t, witness x t →
      Z x t 0 0 = Z x t 1 0 ∧
      ‖Z x t 0 (Fin.last (n 0)) - Z x t 1 (Fin.last (n 1))‖ ≤ η ∧
      (∀ k (i : Fin (n k)), |τ x k i-t| ≤ δ^3 →
        ‖Z x t k i.succ - Z x t k i.castSucc‖ ≤ P) ∧
      ∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
        δ * |τ x k i-t| ≤ C * ‖Z x t k i.succ - Z x t k i.castSucc‖ + η)
    (Bbad : ℝ≥0∞) (hBad : Measure.pi ν bad ≤ Bbad)
    (charge : (Σ k, Fin (n k)) → Fin 4 → V) (cost : (Σ k, Fin (n k)) → Fin 4 → ℝ≥0∞) :
    let test (i : Σ k, Fin (n k)) (r : Fin 4) := {x | x ∈ E ∧ x ∉ bad ∧
      ∃ t b, witness x t ∧ δ^3 < |τ x i.1 i.2-t| ∧
        RoughShortStop (τ x i.1) δ t i.2 b ∧
        RoughShortRoute (τ x i.1) (fun j => hard ⟨i.1,j⟩) i.2 b r}
    (∀ i r, MeasurableSet (test i r)) →
    (∀ i r base, ν (charge i r) {pin | Function.update base (charge i r) pin ∈ test i r} ≤ cost i r) →
    Measure.pi ν E ≤ Bbad + ∑ i, ∑ r,
      cost i r * ∏ v ∈ Finset.univ.erase (charge i r), ν v univ := by
  intro test hm hcond
  exact rough_short_cycle_volume (Measure.pi ν) n τ hard Z hδ hδ3 hC hsize hcard hHard
    E bad witness hSep hWitness hData Bbad _ hBad
    (fun i r => roughPi_update_fiber ν (charge i r) (cost i r) (hm i r) (hcond i r))

/-- A near-witness successor does not lose the launch-to-hit time
gap. The same estimates control the final return after either one
or two intermediate translations. -/
theorem rough_short_successor_clock {a m t δ G : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ^2 ≤ 1/2) (hsmall : G * δ^2 ≤ 1/4)
    (hsep : δ ≤ |m-a|) (hnear : |t-m| ≤ δ^3) :
    δ^3 ≤ |t-a| ∧ |t-m| ≤ |m-a|/2 ∧ G * |t-m| ≤ |m-a|/4 := by
  have htri : |m-a| ≤ |t-m| + |t-a| := by
    calc
      _ = |(m-t)+(t-a)| := by congr 1; ring
      _ ≤ |m-t| + |t-a| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm m t]
  have hδ₃ : δ^3 ≤ δ/2 := by nlinarith [mul_le_mul_of_nonneg_right hδ₂ hδ.le]
  refine ⟨by linarith, by linarith,?_⟩
  by_cases hG : 0 ≤ G
  · have hh := mul_le_mul_of_nonneg_left hnear hG
    have hh' := mul_le_mul_of_nonneg_right hsmall hδ.le
    nlinarith
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hG) (abs_nonneg (t-m))
    linarith [abs_nonneg (m-a)]

/-- A monotone hard intermediate pin cannot bring the observation
closer to the ordinary predecessor than the active hard-pin gap. -/
theorem rough_short_predecessor_clock {s τ t δ : ℝ}
    (hmono : τ ∈ uIcc s t) (hactive : δ^3 ≤ |t-τ|) :
    δ^3 ≤ |t-s| := by
  apply hactive.trans
  rcases mem_uIcc.mp hmono with ⟨hs,ht⟩ | ⟨ht,hs⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr ht),abs_of_nonneg (sub_nonneg.mpr (hs.trans ht))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr ht),abs_of_nonpos (sub_nonpos.mpr (ht.trans hs))]
    linarith

/-- In a same-side route both outer times lie beyond the integration
cutoff used in the corrected-velocity comparison. -/
theorem rough_short_same_side_cutoff {s τ b H : ℝ}
    (hs : H ≤ |s-τ|) (hb : H ≤ |b-τ|)
    (hside : (τ < s ∧ τ < b) ∨ (s < τ ∧ b < τ)) :
    (τ+H ≤ s ∧ τ+H ≤ b) ∨ (s ≤ τ-H ∧ b ≤ τ-H) := by
  rcases hside with ⟨hs',hb'⟩ | ⟨hs',hb'⟩
  · left
    rw [abs_of_pos (sub_pos.mpr hs')] at hs
    rw [abs_of_pos (sub_pos.mpr hb')] at hb
    exact ⟨by linarith,by linarith⟩
  · right
    rw [abs_of_neg (sub_neg.mpr hs')] at hs
    rw [abs_of_neg (sub_neg.mpr hb')] at hb
    exact ⟨by linarith,by linarith⟩

end CoulombR3.Section2
