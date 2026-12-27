import NewtonI.Descent.Pairs
import NewtonI.Descent.Chart
import NewtonI.Descent.Grid

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}

def clocks (s : Separate S) (T : S → ℝ) (i : (graph S).verts) :=
  Sum.elim T T ((endpoints s).symm i)

lemma clocks_left (s : Separate S) (T : S → ℝ) (e : S) : clocks s T (fstV S e) = T e := by
  change Sum.elim T T ((endpoints s).symm ((endpoints s) (.inl e))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma clocks_right (s : Separate S) (T : S → ℝ) (e : S) : clocks s T (sndV S e) = T e := by
  change Sum.elim T T ((endpoints s).symm ((endpoints s) (.inr e))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma adj_time (s : Separate S) (T : S → ℝ) {i j : (graph S).verts}
    {e : S} (m : key e.val = s(i.val,j.val)) : clocks s T i = T e := by
  rcases incident_key m with a|a
  · exact (congrArg (clocks s T) (Subtype.ext a : i = fstV S e)).trans (clocks_left s T e)
  exact (congrArg (clocks s T) (Subtype.ext a : i = sndV S e)).trans (clocks_right s T e)

def Visit (R : Trial A) (hs : R.Stopped) (S : Finset (Edge A.n)) (Q D T : S → ℝ) :=
  ∀ e : S, R.N^(-R.q.c) ≤ R.G.Q e.val ∧
    Q e/2 ≤ R.G.Q e.val ∧ R.G.Q e.val ≤ Q e ∧
    D e/2 ≤ R.G.θ e.val ∧ R.G.θ e.val ≤ D e ∧
    ∃ hd : R.deep e.val, T e ∈ R.traverse hs hd

lemma visit_separate (hs : R.Stopped) (v : Visit R hs S Q D T) : Separate S := by
  intro e f h k i a b
  exact R.matching_deep hs (v ⟨e,h⟩).2.2.2.2.2.choose (v ⟨f,k⟩).2.2.2.2.2.choose a b

lemma visit_descent (s : Separate S) (ok : PrefixOK R ch C₀)
    (v : Visit R ok.stop S Q D T) :
    NewtonI.Coordinates.Descent R ch C₀ (graph S) (clocks s T) := by
  refine ⟨ok,⟨graph_covers S, graph_matching s,?_,?_⟩,?_,?_⟩
  · rintro i j ⟨e,he,a⟩
    rw [← a,label,edge_key]
    exact (v ⟨e,he⟩).1
  · rintro i j ⟨e,he,a⟩
    rw [← a,label,edge_key]
    exact (v ⟨e,he⟩).2.2.2.2.2.choose.2
  · rintro i j ⟨e,he,a⟩
    exact (adj_time s T (e:=⟨e,he⟩) a).trans
      (adj_time s T (e:=⟨e,he⟩) (a.trans (Sym2.eq_swap ..))).symm
  rintro i j ⟨e,he,a⟩
  rw [adj_time s T (e:=⟨e,he⟩) a,← a,label,edge_key]
  exact (v ⟨e,he⟩).2.2.2.2.2

def tile (bg : Background) (m q d : ℝ) :=
  target m (distance m q d) q (2*bg.M) (radius bg)

lemma visit_hit (s : Separate S) (hm : Matches bg A A.n)
    (hs : R.Stopped) (v : Visit R hs S Q D T)
    (b : State A.n) (x : Phases (graph S).verts) (hx : R.P.x = fill b x) :
    readPairs S (Coordinates.observe b (clocks s T) x) ∈ Set.pi univ
      (fun e : S => tile bg R.N⁻¹ (Q e) (D e)) := by
  intro e _
  obtain ⟨_,lo,hi,ll,hh,hd,ht⟩ := v e
  have hn := R.nn
  have hdp : 0 < D e := zero_lt_one.trans_le (hd.2.trans hh)
  obtain ⟨p,r⟩ := class_range (inv_pos.mpr hn) (R.G.pp e.val) (R.G.QQ e.val) hdp
    (R.G.θ_eq e.val) lo hi ll hh
  have eq := R.P.regular.evolve_eq R.P.size (R.traverse_subset hs hd ht)
  change (evolve (clocks s T (fstV S e)) (fill b x) e.val.l,
      evolve (clocks s T (sndV S e)) (fill b x) e.val.r) ∈ _
  rw [clocks_left,clocks_right,← hx,eq]
  exact hit hs hd ht hm p r hi

end
end NewtonI.Descent

