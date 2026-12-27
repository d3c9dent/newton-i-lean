import CoulombR3.Section2.PackLemma
import CoulombR3.Section2.FanTheorem
open Set MeasureTheory SimpleGraph
open scoped Classical
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

theorem path_to_fan {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N} {j : ℕ}
    (hj : j ≤ 300) {L : List (Fin N)} (h : IsSimplePresentPath G x y j L)
    (hl : 3 ≤ L.length) :
    ∃ w : FanWalk N, (w.vert 0 = x ∧ w.vert (Fin.last w.nEdge) = y) ∧
      (x = y → 3 ≤ w.nEdge) ∧
      (∀ i, w.IsInternal i → w.vert i ∈ pathInternals L) ∧
      ∀ i : Fin w.nEdge, G.Adj (w.vert i.castSucc) (w.vert i.succ) := by
  obtain ⟨_,hlen,hx,hy,hchain,hnd,_,hs⟩ := h
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hx
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hy
  let m := L.length - 1
  let v : Fin (m+1) → Fin N := fun i => L[i.val]'(by unfold m at i; omega)
  have adj (i : Fin m) : G.Adj (v i.castSucc) (v i.succ) :=
    hchain.getElem i.val (by unfold m at i; omega)
  have inj (a b : Fin (m+1)) (_ : 0 < a.val) (ha : a.val < m)
      (_ : 0 < b.val) (hb : b.val < m) (hne : a ≠ b) : v a ≠ v b := by
    intro hab
    have ia : a.val < L.dropLast.length := by simpa [m] using ha
    have ib : b.val < L.dropLast.length := by simpa [m] using hb
    apply hne
    apply Fin.ext
    rw [← hnd.getElem_inj_iff (hi := ia) (hj := ib),List.getElem_dropLast,List.getElem_dropLast]
    exact hab
  refine ⟨⟨m,v,by unfold m; omega,fun i => (adj i).ne,inj⟩,⟨hx,hy⟩,?_,?_,adj⟩
  · intro he
    change 3 ≤ L.length - 1
    rcases hs with nd|len
    · have := nd.getElem_inj_iff.mp (hx.trans (he.trans hy.symm))
      omega
    · omega
  · intro i hi
    change 0 < i.val ∧ i.val < L.length - 1 at hi
    have hk : i.val - 1 < L.tail.dropLast.length := by
      rw [List.length_dropLast,List.length_tail]; omega
    apply List.mem_toFinset.mpr
    refine List.mem_iff_getElem.mpr ⟨i.val-1,hk,?_⟩
    rw [List.getElem_dropLast,List.getElem_tail]
    simp only [Nat.sub_add_cancel hi.1]
    rfl

def presentGraph {N : ℕ} (P : GroupSystem N) (T A : ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ (N:ℝ)^(-alpha0) ≤ bulkWeight P T A i j
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,h.2.trans_eq (bulkWeight_symm P T A i j)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem proposition_2_2_fan_packing (B : ExtendedBackground) :
    ∃ (M₀ : ℕ) (Csep : ℝ), 0 < Csep ∧
      ∀ (A₀ Cstar : ℝ), 0 < A₀ → 0 < Cstar →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω),
        ∃ good : Set Ω, MeasurableSet good ∧
          1 - ((N : ℝ) ^ (-(2 : ℝ)) + Real.exp (-((N : ℝ) ^ gamma0)) + Csep / N) ≤ S.P.real good ∧
          ∀ ω ∈ good, ∀ {s : ℝ} {P : GroupSystem N},
          IsPhysicalSystem B.toVlasovBackground S ω s P →
          bulkArmCondition P B.T A₀ ⌊probeLog N⌋₊ Cstar →
          FanExtendedTree (bulkWeight P B.T A₀) (bulkWeight_symm P B.T A₀) ((N : ℝ) ^ (2 : ℝ)) →
          FanPathBound (presentGraph P B.T A₀) M₀ := by
  obtain ⟨M,C,hC,h⟩ := proposition_2_2_fan_physical.{u} B
  refine ⟨M,C,hC,?_⟩
  intro A D ha hd
  obtain ⟨n,hn,hg⟩ := h A D ha hd
  refine ⟨n,hn,?_⟩
  intro N hN Ω _ S
  obtain ⟨good,hm,hp,hw⟩ := hg N hN S
  refine ⟨good,hm,hp,?_⟩
  intro ω hω s P phys arm tree x y j hj F paths dis
  let l := F.equivFin.symm
  have hit (i : Fin F.card) := path_to_fan hj (paths _ (l i).property).1 (paths _ (l i).property).2
  choose w hwalk using hit
  refine hw ω hω phys arm tree w x y (fun i => (hwalk i).1)
    (fun h i => (hwalk i).2.1 h) ?_ (fun i a => ((hwalk i).2.2.2 a).2)
  intro i k hik a ha' b hb' he
  have hne : (l i).val ≠ (l k).val := fun e => hik (l.injective (Subtype.ext e))
  apply Finset.disjoint_left.mp (dis (l i).property (l k).property hne) ((hwalk i).2.2.1 a ha')
  exact he.symm ▸ (hwalk k).2.2.1 b hb'
end CoulombR3.Section2
