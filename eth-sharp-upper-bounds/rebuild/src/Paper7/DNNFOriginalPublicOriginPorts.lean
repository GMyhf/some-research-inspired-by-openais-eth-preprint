import Paper7.DNNFOriginalPublicRawPostorder
import Paper7.NativeArithmeticHandoffFamily
import Paper7.WordMultiTapeSharedMedia

/-! The source parser exposes five physical ports to the generic row
interpreter. The order is an empty parameter counter, the event count,
the bag width, a cleared input, and the finite postorder prefix at its end. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
open OrdinarySource BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource
open Paper7.NativeArithmeticFile

def ports : Placement.Layout 5 11 where
  slot:=![1,4,5,9,10]
  lookup i:=if i=1 then some 0 else if i=4 then some 1 else if i=5 then some 2 else if i=9 then some 3 else if i=10 then some 4 else none
  lookup_slot:=by intro j;fin_cases j <;> rfl
  slot_lookup:=by intro j i eq_;fin_cases j <;> fin_cases i <;> simp_all

def oldTracks : Placement.Layout 7 8:=.prefix (by decide)
def newTracks : Placement.Layout 7 9:=.prefix (by decide)
def dims (T w : ℕ) : Fin 3→ℕ:=![0,T,w]

def wanted (xs : List Bool) (w : ℕ):=Handoff.ready (dims xs.length w) xs [] 0

theorem wants_head (ys : List Bool) (w : ℕ) (k : Fin 5) :
    (wanted ys w).head k=(![0,ys.length,w,0,ys.length] k:ℕ):=by
  fin_cases k <;> first | rfl | change ((ys++[]).length:ℤ)=ys.length;simp

theorem wants_cell (ys : List Bool) (w : ℕ) (k : Fin 5) (z : ℤ) (j : Fin 9) :
    (wanted ys w).tape k z j=(if k.val<3 then decide (j.val<7 ∧ z=0)
      else if k=3 then false else if j=0 then bitsAt ys z else if j=8 then decide (z=0) else false):=by
  fin_cases k
  · exact Handoff.param_initial 0 z j
  · exact Handoff.param_initial ys.length z j
  · exact Handoff.param_initial w z j
  · change Handoff.bitTape [] z j=false
    simp [Handoff.bitTape,Streaming.sym]
  · change Handoff.matrixTape (ys++[]) z j=_
    rw [List.append_nil]
    rfl

theorem wants_low (ys : List Bool) (w : ℕ) (k : Fin 5) (z : ℤ) (l : Fin 7) :
    (wanted ys w).tape k z (newTracks.slot l)=
      (if k.val<3 then decide (z=0) else if k=4 ∧ l=0 then bitsAt ys z else false):=by
  rw [wants_cell]
  have a : (newTracks.slot l).val<7:=l.isLt
  have b : newTracks.slot l≠8:=by intro e;rw [e] at a;contradiction
  have c : newTracks.slot l=0 ↔ l=0:=by simp only [Fin.ext_iff];rfl
  by_cases below : k.val<3
  · simp only [below,if_true,a,true_and]
  · by_cases third : k=3
    · subst k;simp only [below,if_false,if_true,show (3:Fin 5)≠4 from by decide,false_and]
    · have last_ : k=4:=by apply Fin.ext;have :=k.isLt;have ne : k.val≠3:=fun e=>third (Fin.ext e);change k.val=4;omega
      subst k
      simp only [if_neg (show ¬(4:Fin 5).val<3 from by decide),if_neg (show (4:Fin 5)≠3 from by decide),b,c,if_false,true_and]

theorem wants_high (ys : List Bool) (w : ℕ) (k : Fin 5) (z : ℤ) (j : Fin 9) (h : newTracks.lookup j=none) :
    (wanted ys w).tape k z j=decide (k=4 ∧ z=0 ∧ j=8):=by
  have outside : 7≤j.val:=by
    by_contra! small
    have hit:=newTracks.lookup_slot ⟨j.val,small⟩
    change newTracks.lookup j=some _ at hit
    rw [h] at hit;contradiction
  have bad : ¬j.val<7:=by omega
  have not0 : j≠0:=by intro e;subst j;contradiction
  rw [wants_cell]
  by_cases small : k.val<3
  · have ne : k≠4:=by intro e;subst k;contradiction
    simp only [small,if_true,bad,false_and,ne]
  · by_cases third : k=3
    · subst k;simp only [small,if_false,if_true,show (3:Fin 5)≠4 from by decide,false_and,decide_false]
    · have last_ : k=4:=by apply Fin.ext;have :=k.isLt;have ne : k.val≠3:=fun e=>third (Fin.ext e);change k.val=4;omega
      subst k
      simp only [if_neg (show ¬(4:Fin 5).val<3 from by decide),if_neg (show (4:Fin 5)≠3 from by decide),not0,if_false,true_and]
      by_cases top : j=8 <;> simp [top]

theorem measured_head (xs : List Raw.Input) (a w : ℕ) (s : Shape V) (k : Fin 5) :
    (PrefixFile.phaseOutput xs a w s).head (ports.slot k)=(wanted (postorder s) w).head k:=by
  rw [wants_head]
  fin_cases k <;> first | rfl | change ((preorder s).length:ℤ)=(postorder s).length;rw [PrefixFile.counts]

theorem measured_low (xs : List Raw.Input) (a w : ℕ) (s : Shape V) (k : Fin 5) (z : ℤ) (h : Fin 7) :
    (PrefixFile.phaseOutput xs a w s).tape (ports.slot k) z (oldTracks.slot h)=(wanted (postorder s) w).tape k z (newTracks.slot h):=by
  rw [wants_low]
  fin_cases k <;> fin_cases h <;> rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution.measured_low
