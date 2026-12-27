import NewtonI.Coordinates.Final
import NewtonI.Pins.Estimates

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}

def angularSet (P : Trial A) (bg : Background) (p : PinLedger.Plan H)
    (J : Finset (Sym2 H.verts)) :=
  J.filter (fun e => P.G.angle (pinParam bg p.i) (edgeOf P H e))

lemma angular_exclusive (h : J ⊆ edges H.coe) (s : P.Stopped) (f : P.PinFacts bg p.i) :
    Exclusive (angularSet P bg p J) := by
  intro i e he ie g hg ig
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp ie
  obtain ⟨l,rfl⟩ := Sym2.mem_iff_exists.mp ig
  obtain ⟨u,v⟩ := Finset.mem_filter.mp he
  obtain ⟨w,x⟩ := Finset.mem_filter.mp hg
  have a : H.coe.Adj i j := edges_iff.mp (h u)
  have b : H.coe.Adj i l := edges_iff.mp (h w)
  by_contra d
  apply (P.proposition_local s).angle _ (f.angle v) _ (f.angle x)
  rw [show s(i,j) = s(j,i) from Sym2.eq_swap]
  exact Forest.shared P (fun z => a.ne.symm (Subtype.ext z)) (fun z => b.ne (Subtype.ext z))
    (fun z => d ((Sym2.eq_swap.trans (embed_inj H z.symm))))

/-- Discrete data shared by the two histories on unpaired forest edges. -/
structure Linked (L : Layout H.verts) (p : PinLedger.Plan H) (u : PairId A.n → ℝ)
    (J : Finset (Sym2 H.verts)) : Prop where
  mem : J ⊆ edges H.coe
  kept : ∀ e ∈ J, e ∈ p.U.edgeSet
  nonpair : ∀ e ∈ J, e ∉ p.M.edgeSet
  link : ∀ i j : H.verts, s(i,j) ∈ J → L.Link i j (clock H u s(i,j))

def SameAngles (P Q : Trial A) (bg : Background) (p : PinLedger.Plan H)
    (J : Finset (Sym2 H.verts)) :=
  ∀ e ∈ J, P.G.angle (pinParam bg p.i) (edgeOf P H e) ↔
    Q.G.angle (pinParam bg p.i) (edgeOf P H e)

lemma weak_forest (l : Linked L p u J) (T : Twin P Q)
    (est : Estimates P Q bg p u) (ag : SameAngles P Q bg p J) :
    Thin L T (J \ angularSet P bg p J) (P.N ^ (-(pinParam bg p.i).chi / 2)) := by
  intro i j h
  obtain ⟨z,w⟩ := Finset.mem_sdiff.mp h
  have a : H.coe.Adj i j := edges_iff.mp (l.mem z)
  have g := est.forest _ (l.kept _ z) (l.nonpair _ z) (ag _ z)
  exact ⟨a.ne,_,l.link _ _ z,g.1 (fun e => w (Finset.mem_filter.mpr ⟨z,e⟩))⟩

set_option maxHeartbeats 750000 in
lemma matched_forest (l : Linked L p u J) (T : Twin P Q)
    (est : Estimates P Q bg p u) (ag : SameAngles P Q bg p J)
    (a : p.Valid bg P) (b : p.Valid bg Q)
    (h : AtTime P bg H p u) (g : AtTime Q bg H p u)
    (f : P.PinFacts bg p.i) (f' : Q.PinFacts bg p.i)
    (s : P.Stopped) (s' : Q.Stopped) (i j : H.verts) (ij : s(i,j) ∈ angularSet P bg p J) :
    let τ := clock H u s(i,j)
    Near T (pinParam bg p.i) i j τ (loadPrice bg A.b) (P.N^(-pinLevels bg p.i)) ∧
    (∫ t in PinMoment.window (pinParam bg p.i) A.n (P.commonTime Q) τ,
      neighbors T s(i.val,j.val) t) ≤ 8 * P.N^(-10 * (pinParam bg p.i).chi) := by
  obtain ⟨m,y⟩ := Finset.mem_filter.mp ij
  have a' := edges_iff.mp (l.mem m)
  have np := l.nonpair _ m
  have ad : H.coe.Adj i j := a'
  have ea := l.kept _ m
  have b1 := f.angle y
  have b2 := f'.angle ((ag _ m).mp y)
  have hp : P.passing (edgeOf P H s(i,j)) := ⟨b1.1,f.nonbinary (forest_floor a a' np)⟩
  have hq : Q.passing (edgeOf Q H s(i,j)) := ⟨b2.1,f'.nonbinary (forest_floor b a' np)⟩
  have cp := h.centre _ ea b1
  have cq := g.centre _ ea b2
  have bd := (est.forest _ ea np (ag _ m)).2 y
  simp only [edgeOf,show embedEdge H s(i,j) = s(i.val,j.val) from rfl] at hp hq cp cq bd
  apply angular_near (bg:=bg) (i:=p.i) T ad.ne f.matched f.base s s' hp hq cp cq bd

def incidentFee (p : LocalTestParams) (N : ℝ) := 8 * N^(-10*p.chi)

theorem selected_costs (l : Linked L p u J) (T : Twin P Q)
    (est : Estimates P Q bg p u) (ag : SameAngles P Q bg p J)
    (a : p.Valid bg P) (b : p.Valid bg Q)
    (h : AtTime P bg H p u) (g : AtTime Q bg H p u)
    (f : P.PinFacts bg p.i) (f' : Q.PinFacts bg p.i)
    (s : P.Stopped) (s' : Q.Stopped)
    (ha : 0 < α) (hz : 2*ε < k.ζ)
    {G G' : Trial.Chart A} (sub : G.1.sub = H) (sub' : G'.1.sub = H)
    (bP : P.Boundary k c B α ε G) (bQ : Q.Boundary k c B α ε G')
    (fit : L.Fits (P.commonTime Q)) (rp : 0 ≤ ρ)
    (dis : Disjoint S₀ J) (all : S₀ ∪ J = edges H.coe) (cnt : (J.card:ℝ) ≤ m) :
    Costs T L (pinParam bg p.i) S₀ J (angularSet P bg p J)
      m (loadPrice bg A.b) (incidentFee (pinParam bg p.i) P.N) ρ
      (P.N^(-pinLevels bg p.i)) (P.N^(-(pinParam bg p.i).chi/2)) (sparseFee P.N ε α) := by
  have hb0 : 0 ≤ A.b := by linarith only [f.base]
  have hn := P.nn
  refine ⟨by unfold loadPrice; positivity,by unfold incidentFee; positivity,rp,by positivity,
    by positivity,dis,all,cnt,Finset.filter_subset _ _,angular_exclusive l.mem s f,
    weak_forest l T est ag,missing_mass T ha hz sub sub' bP bQ,?_⟩
  intro r hr U X reg Y y cb i j e
  obtain ⟨q,z⟩ := matched_forest l T est ag a b h g f f' s s' i j e
  have m' := (Finset.mem_filter.mp e).1
  exact ⟨_,pin_link hr (fun v => Finset.disjoint_left.mp dis v m')
    (Finset.mem_union_left _ m') (l.link _ _ m') fit reg y cb q.ne z,q⟩
end
end NewtonI.Coordinates


