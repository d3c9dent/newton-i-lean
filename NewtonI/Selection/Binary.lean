import NewtonI.Selection.Boundary
import NewtonI.Branches.Local

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open Branches
variable (P : Ranks) {α c B ξ : ℝ} {S : Finset (Fin A.n)}

def dimer {n : ℕ} (e : Edge n) : (Complete n).Subgraph :=
  (Complete n).subgraphOfAdj (show (Complete n).Adj e.l e.r from e.ne)

lemma dimer_mem {n : ℕ} {e : Edge n} {D : (Complete n).Subgraph} : dimer e ≤ D ↔ key e ∈ D.edgeSet := by
  simp [dimer,Timing.key]

def starZ (c B α : ℝ) (e : Edge A.n) :=
  selectionZ (R.marked P.ν) (dimer e) P.r (tilt29 R.N α 1) (R.paperWeight P c B)

def starStop (c B α ξ : ℝ) :=
  ∀ e, R.P.tiny e → R.starZ P c B α e ≤ R.N^ξ * R.G.w e
def starClear (c B α ξ : ℝ) :=
  ∀ e, R.P.tiny e → R.starZ P c B α e < R.N^ξ * R.G.w e

lemma c_starZ (c B α : ℝ) (e : Edge A.n) :
    Continuous (fun t => (R.earlier t).starZ P c B α e) :=
  R.c_selection P c B (dimer e) (tilt29 R.N α 1)

lemma first_star (hp : 0 < R.P.s) (prior : ∀ t ∈ Ico 0 R.P.s, (R.earlier t).starClear P c B α ξ) :
    R.starStop P c B α ξ := by
  intro e he
  have h := isClosed_le (R.c_starZ P c B α e) ((continuous_const (y:=R.N^ξ)).mul (R.c_weight e))
  have hs : Ico 0 R.P.s ⊆ {t | (R.earlier t).starZ P c B α e ≤ R.N^ξ * (R.earlier t).G.w e} :=
    fun t ht => (prior t ht e he).le
  have hh := closure_minimal hs h
  rw [closure_Ico hp.ne] at hh
  have hx := hh (right_mem_Icc.mpr hp.le)
  change (R.earlier R.P.s).starZ P c B α e ≤ R.N^ξ * (R.earlier R.P.s).G.w e at hx
  rwa [R.earlier_end] at hx

lemma marked_iff (hn : P.ν = R.L.nu) :
    key e ∈ R.marked P.ν ↔ R.G.fuse R.L e := by
  simp [marked,key_ne,label,hn,Local.Edges.fuse]

lemma marked_unique (hn : P.ν = R.L.nu) (s : R.Stopped) (hb : R.P.tiny e)
    (hi : e.touch i) (hf : f.touch i) (he : key f ∈ R.marked P.ν) : e = f := by
  by_contra ne
  exact (R.proposition_local s).matching e (R.binary_fuse hb) f ((R.marked_iff P hn).mp he)
    (R.adj.mpr (Edge.adj_iff.mpr ⟨ne,i,hi,hf⟩))

lemma star_rank (hn : P.ν = R.L.nu) (s : R.Stopped) (hb : R.P.tiny e)
    (hi : e.touch i) (hs : i ∉ S) (hd : dimer e ≤ Branches.star hs) :
    R.markRank P (Branches.star hs) = 1 := by
  have eq : (Branches.star hs).edgeSet ∩ (↑(R.marked P.ν) : Set _) = {key e} := by
    ext l
    constructor
    · rintro ⟨hl,hm⟩
      rw [star_edges] at hl
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
      have ne : i ≠ j := fun he => hs (he.symm ▸ hj)
      rw [← key_make ne] at hm ⊢
      exact congrArg key (R.marked_unique P hn s hb hi (Edge.first ne) hm).symm
    intro hl
    rw [mem_singleton_iff] at hl
    subst l
    exact ⟨dimer_mem.mp hd,(R.marked_iff P hn).mpr (R.binary_fuse hb)⟩
  unfold markRank seedRank29 mark29
  rw [eq,ncard_singleton,Nat.card_coe_set_eq,star_verts,ncard_coe_finset,
    Finset.card_insert_of_notMem hs,star_size, Nat.sub_self,zero_add]

end
end NewtonI.Physical.Trial
