import NewtonI.Outside.NetCompare
import NewtonI.Diagonal.Binary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open NewtonI.Linear NewtonI.Linear.System NewtonI.Dress
set_option maxRecDepth 4000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 2000000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t : ℝ} {i v j : Fin A.n}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d ξ : ℝ} {M : ℕ} {deep : Bool}

lemma signed_pair {i j : Fin A.n} (h : i ≠ j) (t : ℝ) :
    R.signed S (R.label s(i,j)) t = R.signed S (Edge.make h) t := by
  rw [show R.label s(i,j) = Edge.make h from edge_pair R.thre h]

lemma binary_partner (hl : (R.scheme S P H₀ d M ξ deep).linked i) :
    ∃ v, i ≠ v ∧ s(i,v) ∈ R.binarySet :=
  hl

lemma binary_unique (hv : i ≠ v) (hw : i ≠ j)
    (h₁ : s(i,v) ∈ R.binarySet) (h₂ : s(i,j) ∈ R.binarySet) : v = j := by
  have ht₁ : (Edge.make hv).touch i := Edge.first hv
  have ht₂ : (Edge.make hw).touch i := Edge.first hw
  have htiny₁ : R.P.tiny (Edge.make hv) := by
    have : R.P.tiny (R.label s(i,v)) := h₁
    rwa [show R.label s(i,v) = Edge.make hv from edge_pair R.thre hv] at this
  have htiny₂ : R.P.tiny (Edge.make hw) := by
    have : R.P.tiny (R.label s(i,j)) := h₂
    rwa [show R.label s(i,j) = Edge.make hw from edge_pair R.thre hw] at this
  have he := Edge.unique R.init.matching ht₁ ht₂ htiny₁ htiny₂
  have hj : (Edge.make hv).touch j := by
    rw [he]
    exact Edge.second hw
  exact (((Edge.endpoints hv).mp hj).resolve_left hw.symm).symm

lemma partner_eq {w : Fin A.n} (hv : i ≠ v) (hw : i ≠ w)
    (hb : s(i,v) ∈ R.binarySet) (hbw : s(i,w) ∈ R.binarySet) : w = v :=
  (binary_unique R hv hw hb hbw).symm

lemma binary_not_star (hv : i ≠ v) (hj : i ≠ j) (hjv : v ≠ j)
    (hb : s(i,v) ∈ R.binarySet) :
    s(i,j) ∉ R.binarySet ∧ s(v,j) ∉ R.binarySet := by
  constructor
  · intro hbin
    exact hjv (binary_unique R hv hj hb hbin)
  · intro hbin
    have hb' : s(v,i) ∈ R.binarySet := by rwa [Sym2.eq_swap]
    exact hj (binary_unique R hv.symm hjv hb' hbin)

lemma binary_move
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (hj : i ≠ j) (hjv : v ≠ j) :
    (R.scheme S P H₀ d M ξ deep).move i s(i,j) j ∧
      (R.scheme S P H₀ d M ξ deep).move i s(v,j) j := by
  have hn := binary_not_star R hv hj hjv hb
  constructor
  · refine ⟨hn.1, Or.inr ⟨v, hv, hb, i, Or.inl rfl, hj, rfl⟩⟩
  · refine ⟨hn.2, Or.inr ⟨v, hv, hb, v, Or.inr rfl, hjv, rfl⟩⟩

lemma binary_next
    (P : Ranks) (H₀ : (Complete A.n).Subgraph) (d ξ : ℝ) (M : ℕ) (deep : Bool)
    (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet)
    (hj : i ≠ j) (hjv : v ≠ j) :
    j ∈ (R.scheme S P H₀ d M ξ deep).net.next i s(i,j) ∧
      j ∈ (R.scheme S P H₀ d M ξ deep).net.next i s(v,j) := by
  have hm := binary_move R S P H₀ d ξ M deep hv hb hj hjv
  constructor
  · exact Finset.mem_filter.mpr ⟨by simp [Sym2.mem_iff], hm.1⟩
  · exact Finset.mem_filter.mpr ⟨by simp [Sym2.mem_iff], hm.2⟩

lemma join_deriv {z₁ z₂ v₁ v₂ : ℝ → R3} {σ : Set ℝ} {u : ℝ}
    (h₁ : HasDerivWithinAt z₁ (v₁ u) σ u) (h₂ : HasDerivWithinAt z₂ (v₂ u) σ u) :
    HasDerivWithinAt (fun t => Dress.join (z₁ t) (z₂ t)) (Dress.join (v₁ u) (v₂ u)) σ u := by
  have cX : HasDerivWithinAt (fun _ : ℝ => (injX : R3 →L[ℝ] Phase)) 0 σ u :=
    hasDerivWithinAt_const _ _ _
  have cY : HasDerivWithinAt (fun _ : ℝ => (injY : R3 →L[ℝ] Phase)) 0 σ u :=
    hasDerivWithinAt_const _ _ _
  have dX := cX.clm_apply h₁
  have dY := cY.clm_apply h₂
  convert dX.add dY
  · simp [Dress.join]
  · simp [Dress.join]

lemma transfer_zero (Sys : System 0 (R.commonTime S) Phase)
    {s0 t0 : ℝ} (hs : s0 ∈ R.commonSet S) (ht : t0 ∈ R.commonSet S) :
    Sys.transfer t0 s0 0 = 0 := by
  have hu := Sys.unique hs ht (x:=fun _ => 0) (v:=fun _ => 0)
    (fun u _ => hasDerivWithinAt_const _ _ _)
    (fun u _ => by
      have hz : Sys.L u 0 = 0 := map_zero _
      simpa [hz] using hasDerivWithinAt_const (c:=(0:Phase)) (s:=uIcc s0 t0) u)
  exact hu.symm

end
end NewtonI.Physical.Trial
