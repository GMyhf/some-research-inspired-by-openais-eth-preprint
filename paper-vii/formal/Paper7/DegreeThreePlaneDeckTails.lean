import Paper7.DegreeThreePlaneTails
import Paper7.DegreeThreeCrossSeries

/-! Splitting a finite exact list of compulsory edges preserves either
geometric tail of every original edge. No compulsory witness is needed
for an empty crossing list. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.DeckTails
open Series
open DiamondWiring
open scoped Classical
variable {L:Type}
structure Result (W:Wired L) (track:ℕ→L) (k:ℕ) extends Series.Result W track k where
  extent:W.E↪(deck W track k).E
  tail:∀z e,(tours z).Uses (extent e)↔z.1.Uses e

def initial (W:Wired L) (track:ℕ→L):Result W track 0 where
  tours:=⟨Prod.fst,fun t=>(t,Fin.elim0),fun _=>Prod.ext rfl (Subsingleton.elim ..),fun _=>rfl⟩
  old:=fun _ _=>Iff.rfl
  color:=fun _ j _=>Fin.elim0 j
  extent:=Function.Embedding.refl _
  tail:=fun _ _=>Iff.rfl

def append_ {k:ℕ} (W:Wired L) (track:ℕ→L) (r:Result W track k) (side:Bool)
    (forced:∀t:W.G.Tour,t.Uses (W.signal (track k))):Result W track (k+1):=by
  let d:=deck W track k
  let i:=keep k (track k)
  have necessary (t:d.G.Tour):t.Uses (d.signal i):=by
    obtain ⟨z,rfl⟩:=r.tours.surjective t
    exact (r.old _ _).mpr (forced z.1)
  let mid:=r.tours.prodCongr (Equiv.refl Bool)
  let eq:=(part k).trans (mid.trans (choices d i necessary))
  refine {tours:=eq,old:=?_,color:=?_,extent:=r.extent.trans (Tails.splitEmb (d.signal i) (fun _=>side)),tail:=?_}
  · intro z l;exact (kept d i necessary (mid (part k z)) (keep k l)).trans (r.old (part k z).1 l)
  · intro z j b
    refine Fin.lastCases ?_ (fun j=>?_) j
    · change (eq z).Uses ((split d i).signal (Fin.lastCases (.inr b) (fun v=>.inl (shade k v b)) (Fin.last k))) ↔ _
      rw [Fin.lastCases_last];exact flags d i necessary (mid (part k z)) b
    · change (eq z).Uses ((split d i).signal (Fin.lastCases (.inr b) (fun v=>.inl (shade k v b)) j.castSucc)) ↔ _
      rw [Fin.lastCases_castSucc]
      exact (kept d i necessary (mid (part k z)) (shade k j b)).trans (r.color (part k z).1 j b)
  · intro z e
    let v:=mid (part k z)
    exact (Tails.splitTruth d.G (d.signal i) (fun _=>side) (⟨v.1,necessary v.1⟩,v.2) (r.extent e)).trans (r.tail (part k z).1 e)

def build (W:Wired L) (track:ℕ→L) (side:ℕ→Bool):(k:ℕ)→
    (∀i<k,∀t:W.G.Tour,t.Uses (W.signal (track i)))→Result W track k
  | 0,_=>initial W track
  | k+1,h=>append_ W track (build W track side k (fun i hi=>h i (by omega))) (side k) (h k (by omega))
end Paper7.DegreeThreeHamiltonian.PlaneCross.DeckTails
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.DeckTails.build
