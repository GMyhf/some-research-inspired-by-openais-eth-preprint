import Paper7.DNNFOriginalPublicClauseSafety
import Paper7.DNNFOriginalPublicOriginQuery

/-! Reverse chronological insertion compacts a sparse bank without
changing the order of the surviving variable names. A slot contains
one presence bit followed by the actual source-width name bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream OrdinaryFile.Writer SourceTape SourceTape.BagSource
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open Origins.Operand BagScan ClauseScan

def word (x : Option (Fin m)) : ℕ→Bool
  | 0=>x.isSome
  | j+1=>x.elim false (fun v=>v.val.testBit j)

def packed (xs : List (Fin m)) (u j : ℕ):=word xs[u]? j
def cell (b a u j : ℕ):=location b a u+j

def BankAt (mem : ℤ→Bool) (b q : ℕ) (xs : List (Fin m)) :=
  ∀u<q,∀j<addressWidth m+1,mem (cell b (addressWidth m) u j)=packed xs u j

def keep (ys : List (Fin m)) (x : Option (Fin m)):=x.elim false (fun x=>decide (x∉ys))
def remain (xs ys : List (Fin m)) (w t : ℕ):=(xs.drop (w-t)).filter (fun x=>decide (x∉ys))

theorem empty_ (xs ys : List (Fin m)) (w : ℕ) (fit:xs.length≤w):remain xs ys w 0=[]:=by simp [remain,List.drop_of_length_le fit]
theorem finish (xs ys : List (Fin m)) (w : ℕ) : remain xs ys w w=xs.filter (fun x=>decide (x∉ys)):=by simp [remain]

theorem transition (xs ys : List (Fin m)) (w t h j : ℕ) (ht:t<w):
    let u:=w-(t+1)
    packed (remain xs ys w (t+1)) h j=
      if keep ys xs[u]? then (if h=0 then packed xs u j else packed (remain xs ys w t) (h-1) j)
      else packed (remain xs ys w t) h j:=by
  let u:=w-(t+1)
  have su:w-t=u+1:=by dsimp [u];omega
  change packed ((xs.drop u).filter _) h j=_
  by_cases valid:u<xs.length
  · let x:=xs[u]
    have here:xs[u]?=some x:=List.getElem?_eq_getElem valid
    have expand : xs.drop u=x::xs.drop (u+1):=List.drop_eq_getElem_cons valid
    rw [expand];change word ((x::xs.drop (u+1)).filter (fun y=>decide (y∉ys)))[h]? j=if keep ys xs[u]? then _ else _
    rw [here]
    by_cases active:x∉ys
    · simp only [List.filter_cons,decide_eq_true active,if_true,keep,Option.elim_some]
      cases h with
      | zero=>change word (some x) j=word xs[u]? j;rw [here]
      | succ h=>change word ((xs.drop (u+1)).filter _)[h]? j=word ((xs.drop (w-t)).filter _)[h]? j;rw [su]
    · simp only [List.filter_cons,decide_eq_false active,Bool.false_eq_true,if_false,keep,Option.elim_some]
      change word ((xs.drop (u+1)).filter _)[h]? j=word ((xs.drop (w-t)).filter _)[h]? j;rw [su]
  · have past:xs.length≤u:=by omega
    have far:xs.length≤w-t:=by omega
    simp only [u] at past ⊢
    simp [remain,packed,List.getElem?_eq_none past,List.drop_of_length_le past,List.drop_of_length_le far,keep]

theorem ordered (e : V≃Fin n) [DecidableEq V] (X Y : Finset V):
    ((Coordinates.listing e X).values.filter (fun x=>decide (x∉Y)))=(Coordinates.listing e (X\Y)).values:=by
  simp only [Coordinates.listing,(Coordinates.filter_spec ..).1,List.filter_filter]
  apply List.filter_congr;intro x _
  simp [Finset.mem_sdiff,Bool.and_comm]

theorem cell_room (b a q u : ℕ) (hu:u<q):location b a u+1+a≤location b a q:=by
  have bill:=Nat.mul_le_mul_right (a+1) hu;rw [Nat.succ_mul] at bill;unfold location;omega

theorem named_slot (mem : ℤ→Bool) (x : Fin m) (ys : List (Fin m)) (src b q u : ℕ) (hu:u<q)
    (key : ∀j : Fin (addressWidth m),mem (src+j.val:ℕ)=x.val.testBit j.val) (bank : BankAt mem b q ys) :
    observed mem src (location b (addressWidth m) u) (addressWidth m)=decide (ys[u]?=some x):=by
  let a:=addressWidth m
  let f:=location b a u
  have tag:mem (f:ℕ)=(ys[u]?).isSome:=by simpa only [cell,Nat.add_zero,packed,word] using bank u hu 0 (by omega)
  have bits (j : Fin a):mem (f+1+j.val:ℕ)=word ys[u]? (j.val+1):=by
    have v:=bank u hu (j.val+1) (Nat.succ_lt_succ j.isLt)
    simpa only [cell,packed,f,show 1+j.val=j.val+1 by omega,Nat.add_assoc] using v
  cases act:ys[u]? with
  | none=>simp [observed,tag,act,f,a] at *
  | some y=>
    apply Bool.eq_iff_iff.mpr
    change (mem (f:ℕ) && decide (∀j : Fin a,mem (src+j.val:ℕ)=mem (f+1+j.val:ℕ)))=true ↔ _
    simp only [tag,act,Option.isSome_some,Bool.true_and,decide_eq_true_eq,Option.some.injEq,key,bits,word,Option.elim_some]
    exact ⟨fun h=>(addressBits_inj m (funext h)).symm,fun h=>h ▸ fun _=>rfl⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.transition
