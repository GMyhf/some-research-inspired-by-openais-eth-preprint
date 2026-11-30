import Paper7.DegreeThreeCrossDiamondEquiv
import Mathlib.Data.Fin.Tuple.Basic

/-! Successive doubling of explicitly marked compulsory crossbars. The
actual wire graph has exactly the original spanning tour plus its one
independent parallel choice per doubled crossbar. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Series
open Equiv DiamondWiring
open scoped Classical
variable {L:Type}
def Labels (L:Type):ℕ→Type
  | 0=>L
  | k+1=>Labels L k⊕Bool
def keep : (k:ℕ)→L→Labels L k
  | 0,l=>l
  | k+1,l=>.inl (keep k l)
def shade : (k:ℕ)→Fin k→Bool→Labels L k
  | 0,j,_=>Fin.elim0 j
  | k+1,j,b=>Fin.lastCases (.inr b) (fun i=>.inl (shade k i b)) j
def deck (W:Wired L) (track:ℕ→L):(k:ℕ)→Wired (Labels L k)
  | 0=>W
  | k+1=>split (deck W track k) (keep k (track k))

def part {A:Type} (k:ℕ):(A×(Fin (k+1)→Bool))≃(A×(Fin k→Bool))×Bool where
  toFun z:=((z.1,fun j=>z.2 j.castSucc),z.2 (Fin.last k))
  invFun z:=(z.1.1,Fin.snoc z.1.2 z.2)
  left_inv z:=by rcases z with ⟨a,f⟩;exact congrArg (fun v=>(a,v)) (Fin.snoc_init_self f)
  right_inv z:=by rcases z with ⟨⟨a,f⟩,b⟩;simp [Fin.snoc_castSucc,Fin.snoc_last]

structure Result (W:Wired L) (track:ℕ→L) (k:ℕ) where
  tours:(W.G.Tour×(Fin k→Bool))≃(deck W track k).G.Tour
  old:∀z l,(tours z).Uses ((deck W track k).signal (keep k l))↔z.1.Uses (W.signal l)
  color:∀z j b,(tours z).Uses ((deck W track k).signal (shade k j b))↔z.2 j=b

def represent (W:Wired L) (track:ℕ→L) (forced:∀(t:W.G.Tour)(i:ℕ),t.Uses (W.signal (track i))):
    (k:ℕ)→Result W track k
  | 0=>{
      tours:=⟨Prod.fst,fun t=>(t,Fin.elim0),fun z=>Prod.ext rfl (Subsingleton.elim ..),fun _=>rfl⟩
      old:=fun _ _=>Iff.rfl
      color:=fun _ j _=>Fin.elim0 j}
  | k+1=>by
    let d:=deck W track k
    let r:=represent W track forced k
    let i:=keep k (track k)
    have all_ (t:d.G.Tour):t.Uses (d.signal i):=by
      obtain ⟨z,rfl⟩:=r.tours.surjective t
      exact (r.old _ _).mpr (forced z.1 k)
    let mid:=r.tours.prodCongr (Equiv.refl Bool)
    let eq:=(part k).trans (mid.trans (choices d i all_))
    refine ⟨eq,?_,?_⟩
    · intro z l
      exact (kept d i all_ (mid (part k z)) (keep k l)).trans (r.old (part k z).1 l)
    · intro z j b
      refine Fin.lastCases ?_ (fun j=>?_) j
      · change (eq z).Uses ((split d i).signal (Fin.lastCases (.inr b) (fun v=>.inl (shade k v b)) (Fin.last k))) ↔ _
        rw [Fin.lastCases_last]
        exact flags d i all_ (mid (part k z)) b
      · change (eq z).Uses ((split d i).signal (Fin.lastCases (.inr b) (fun v=>.inl (shade k v b)) j.castSucc)) ↔ _
        rw [Fin.lastCases_castSucc]
        exact (kept d i all_ (mid (part k z)) (shade k j b)).trans (r.color (part k z).1 j b)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Series
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Series.represent
