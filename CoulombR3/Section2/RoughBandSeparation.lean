import CoulombR3.Section2.RoughLongOrder

/-! Every route leaving a selected ball crosses its specifically
chosen cut in the degree-two band. -/

open SimpleGraph Set
open scoped Sym2

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices on the chosen band walk are forced on the geodesic from
the centre towards any exterior vertex that meets its inner endpoint. -/
theorem rough_band_prefix (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj]
    (centre far : V) {level : ℕ} (hlevel : 0 < level)
    (hfar : level + 4 ≤ U.dist centre far) {a b : V}
    (p : U.Walk a b) (hp : p.length = 4)
    (ha : a = (treePath U hU centre far).getVert level)
    (hb : U.dist centre b = level + 4)
    (hdeg : ∀ v, level ≤ U.dist centre v → U.dist centre v ≤ level + 4 → U.degree v = 2) :
    ∀ k ≤ 4, p.getVert k = (treePath U hU centre far).getVert (level + k) := by
  let q := treePath U hU centre far
  let r := treePath U hU centre a
  have hq : q.length = U.dist centre far := treePath_length U hU centre far
  have hqa : U.dist centre a = level := ha ▸ geodesic_getVert_dist U hU centre far q hq (by omega)
  have hr : r.length = level := (treePath_length U hU centre a).trans hqa
  have hrp : (r.append p).length = U.dist centre b := by rw [Walk.length_append, hr, hp, hb]
  have hd (k : ℕ) (hk : k ≤ 4) : U.dist centre (p.getVert k) = level + k := by
    have hx := geodesic_getVert_dist U hU centre b (r.append p) hrp
      (i := level + k) (by omega)
    rw [Walk.getVert_append, hr, if_neg (by omega), Nat.add_sub_cancel_left] at hx
    exact hx
  have hqd (k : ℕ) (hk : k ≤ 4) : U.dist centre (q.getVert (level + k)) = level + k :=
    geodesic_getVert_dist U hU centre far q hq (by omega)
  intro k hk
  induction k with
  | zero => simpa only [Walk.getVert_zero, add_zero] using ha
  | succ k ih =>
    have he := ih (by omega)
    have ht := treeChildren_card U hU centre (p.getVert k) (by rw [hd k (by omega)]; omega)
    rw [hdeg _ (by rw [hd k (by omega)]; omega) (by rw [hd k (by omega)]; omega)] at ht
    have hpchild : p.getVert (k + 1) ∈ treeChildren U centre (p.getVert k) := by
      simp only [treeChildren, Finset.mem_filter, mem_neighborFinset]
      exact ⟨p.adj_getVert_succ (by omega), by rw [hd _ hk, hd _ (by omega)]; omega⟩
    have hqchild : q.getVert (level + (k + 1)) ∈ treeChildren U centre (p.getVert k) := by
      simp only [treeChildren, Finset.mem_filter, mem_neighborFinset]
      rw [he]
      exact ⟨q.adj_getVert_succ (i := level + k) (by omega),
        by rw [hqd _ hk, hqd _ (by omega)]; omega⟩
    exact Finset.card_le_one.mp (by omega : (treeChildren U centre (p.getVert k)).card ≤ 1)
      _ hpchild _ hqchild

/-- Cutting one edge of every band segment separates its centre from
all vertices beyond the band. The cut edge may be chosen separately
on each segment. -/
theorem rough_cut_band_separates (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj]
    (G : SimpleGraph V) (hG : G ≤ U) (centre far : V) {level : ℕ}
    (hlevel : 0 < level) (hfar : level + 4 ≤ U.dist centre far)
    (hdeg : ∀ v, level ≤ U.dist centre v → U.dist centre v ≤ level + 4 → U.degree v = 2)
    (hcut : ∀ a, U.dist centre a = level →
      ∃ b, U.dist centre b = level + 4 ∧ ∃ p : U.Walk a b, p.length = 4 ∧
        ∃ i : Fin 4, ¬ G.Adj (p.getVert i.val) (p.getVert (i.val + 1))) :
    ¬ G.Reachable centre far := by
  intro h
  let q := treePath U hU centre far
  have hq : q.length = U.dist centre far := treePath_length U hU centre far
  let a := q.getVert level
  have ha : U.dist centre a = level :=
    geodesic_getVert_dist U hU centre far q hq (by omega)
  obtain ⟨b, hb, p, hp, i, hi⟩ := hcut a ha
  have hpre := rough_band_prefix U hU centre far hlevel hfar p hp rfl hb hdeg
  obtain ⟨s, hs⟩ := h.exists_isPath
  have he : s.mapLe hG = q := eq_treePath_of_isPath U hU ((Walk.isPath_mapLe hG).2 hs)
  have hlen : s.length = q.length := by rw [← he, Walk.length_mapLe]
  have hvert (k : ℕ) : q.getVert k = s.getVert k := by rw [← he, Walk.mapLe, Walk.getVert_map]; rfl
  have hadj := s.adj_getVert_succ (i := level + i.val) (by omega)
  apply hi
  rw [hpre _ (by omega), hpre _ (by omega), hvert, hvert]
  exact hadj

namespace RoughOutwardFour

variable {U : SimpleGraph V} {hU : U.IsTree} {root : V}

theorem walk_root_depth (S : RoughOutwardFour U hU root) {k : ℕ} (hk : k ≤ 4) :
    U.dist root (S.walk.getVert k) = U.dist root S.first + k := by
  classical
  let p := treePath U hU root S.first
  have hp : p.length = U.dist root S.first := treePath_length U hU root S.first
  have hl : (p.append S.walk).length = U.dist root S.last := by
    rw [Walk.length_append, hp, S.length_eq, S.rooted]
  have h := geodesic_getVert_dist U hU root S.last _ hl
    (i := p.length + k) (by rw [Walk.length_append, S.length_eq]; omega)
  rwa [Walk.getVert_append, if_neg (by omega), Nat.add_sub_cancel_left, hp] at h

/-- The interior vertices dropped while replacing the two velocities.
The second cut child itself remains and gets a new phase at time zero. -/
def discarded (S : RoughOutwardFour U hU root) (i j : Fin 4) : Set V :=
  {v | ∃ k : ℕ, i.val < k ∧ k ≤ j.val ∧ S.walk.getVert k = v}

/-- A discarded vertex cannot be a surviving parent of any retained
vertex. A forward edge leaving the discarded stretch must enter the
new root at the second pin. -/
theorem discarded_outgoing [DecidableRel U.Adj] (S : RoughOutwardFour U hU root)
    (i j : Fin 4) (deg : ∀ k, i.val < k → k ≤ j.val → U.degree (S.walk.getVert k) = 2)
    {v w : V} (hv : v ∈ S.discarded i j) (hw : w ∉ S.discarded i j)
    (hadj : U.Adj v w) (hdepth : U.dist root v < U.dist root w) : w = S.child j := by
  obtain ⟨k, hik, hkj, rfl⟩ := hv
  have hk : k < 4 := hkj.trans_lt j.isLt
  have hp : S.walk.IsPath := by rw [S.walk_eq]; exact treePath_isPath U hU _ _
  let x := S.walk.getVert (k - 1)
  let y := S.walk.getVert (k + 1)
  have hx : U.Adj (S.walk.getVert k) x := by
    have h := S.walk.adj_getVert_succ (i := k-1) (by rw [S.length_eq]; omega)
    simpa [x, Nat.sub_add_cancel (show 0 < k by omega)] using h.symm
  have hy : U.Adj (S.walk.getVert k) y :=
    S.walk.adj_getVert_succ (i := k) (S.length_eq ▸ hk)
  have hxy : x ≠ y := by
    intro h
    have he := hp.getVert_injOn (show k - 1 ∈ Iic S.walk.length from by change _ ≤ S.walk.length; rw [S.length_eq]; omega)
      (show k+1 ∈ Iic S.walk.length from by change _ ≤ S.walk.length; rw [S.length_eq]; omega) h
    omega
  have hxw : w ≠ x := by
    rintro rfl
    change U.dist root (S.walk.getVert k) < U.dist root (S.walk.getVert (k - 1)) at hdepth
    rw [S.walk_root_depth (by omega), S.walk_root_depth (by omega)] at hdepth
    omega
  have hyw : w = y := by
    by_contra hne
    have hsub : ({w,x,y} : Finset V) ⊆ U.neighborFinset (S.walk.getVert k) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa only [mem_neighborFinset] using ‹U.Adj (S.walk.getVert k) _›
    have hc := Finset.card_le_card hsub
    rw [U.card_neighborFinset_eq_degree, deg k hik hkj] at hc
    simp [hxw, hne, hxy] at hc
  have hj : k = j.val := by
    by_contra h
    apply hw
    exact ⟨k+1, by omega, by omega, hyw.symm⟩
  rw [hyw]
  exact congrArg S.walk.getVert (congrArg (· + 1) hj)

end RoughOutwardFour

end CoulombR3.Section2
