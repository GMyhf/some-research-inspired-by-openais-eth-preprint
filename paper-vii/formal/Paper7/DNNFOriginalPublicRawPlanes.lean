import Paper7.DNNFOriginalPublicRawPostorder
import Paper7.DNNFOriginalPublicClauseMachine
import Paper7.WordMultiTapeScatteredMemory
import Paper7.WordMultiTapeCuboidReadOnly
import Paper7.NativeBinaryMemory

/-! A single packed byte stream describes the actual initial tape for
both original NF2 machines. All remaining tape cells and all heads
are genuinely blank at entry. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open SourceTape SourceTape.BagSource WordSimulation.MultiTape CounterCode.Stmt.Emitter CounterCode
open ScatteredInput NativeBinary

def bytes (xs : List Raw.Input):=List.ofFn (fun u : Fin (xs.length*8)=>
  Raw.alphabet.put xs[u.val/8]? ⟨u.val%8,Nat.mod_lt _ (by decide)⟩)
def sourceFields (where_ : Fin k) (size : Term d) : Fin k→Fin 8→Option (ScatteredInput.Field (Term d)):=
  fun i h=>if i=where_ then some ⟨.constant 0,size,8,h.val⟩ else none

theorem empty (h : Fin 8): Raw.alphabet.put none h=false:=by fin_cases h <;> rfl

theorem actual_byte (xs : List Raw.Input) (n : ℕ) (i : Fin 8) (fit:n<xs.length) :
    memory (bytes xs) ((8*n+i.val:ℕ):ℤ)=Raw.alphabet.put xs[n]? i:=by
  have inside:8*n+i.val<xs.length*8:=by have more:=Nat.mul_le_mul_right 8 fit;rw [Nat.succ_mul] at more;rw [Nat.mul_comm 8];omega
  let k : Fin (bytes xs).length:=⟨8*n+i.val,by simpa [bytes] using inside⟩
  have val:=memory_at (bytes xs) k
  have radix:=BooleanTree.Cuboid.radix n i.val 8 i.isLt
  simp only [bytes,List.get_eq_getElem,List.getElem_ofFn,k] at val
  have off:(8*n+i.val)/8=n:=by simpa only [Nat.mul_comm 8] using radix.1
  have ix : (⟨(8*n+i.val)%8,Nat.mod_lt _ (by decide)⟩:Fin 8)=i:=Fin.ext (by simpa only [Nat.mul_comm 8] using radix.2)
  apply val.trans;rw [off,ix]

theorem bounded (port : Fin k) (size : Term d) (v : Fin d→ℕ) (N : ℕ) (fit:8*size.eval v≤N) :
    ∀i h f,sourceFields port size i h=some f→(f.values v).valid N:=by
  intro i h f p;by_cases hit:i=port
  · simp only [sourceFields,if_pos hit,Option.some.injEq] at p
    subst f;intro t ht
    change 0+8*t+h.val<N;change t<size.eval v at ht
    have more:=Nat.mul_le_mul_left 8 ht;rw [Nat.mul_succ] at more;omega
  · simp [sourceFields,hit] at p

theorem field_source (port : Fin k) (size : Term d) (v : Fin d→ℕ) (xs : List Raw.Input) (dim:size.eval v=xs.length)
    (i : Fin k) (z : ℤ) (h : Fin 8) :
    media (evaluated (sourceFields port size) v) (memory (bytes xs)) i z h=
      if i=port then Raw.alphabet.put (Fold.disk xs z) h else false:=by
  by_cases hit:i=port
  · simp only [media,evaluated,sourceFields,if_pos hit,Option.map_some,Option.getD_some,Field.read,Field.values,dim]
    by_cases inz:0≤z ∧ z<(xs.length:ℤ)
    · rw [if_pos inz];have value_:=actual_byte xs z.toNat h (by omega)
      simpa only [Field.index,Term.eval,Nat.zero_add,Fold.disk,if_neg (Int.not_lt_of_ge inz.1)] using value_
    · rw [if_neg inz];by_cases lower:z<0
      · simp [Fold.disk,lower,empty]
      · have beyond:xs.length≤z.toNat:=by omega
        simp [Fold.disk,lower,List.getElem?_eq_none beyond,empty]
  · simp only [media,evaluated,sourceFields,if_neg hit,Option.map_none,Option.getD_none]

structure Initial (C : Config q k 8) (port : Fin k) (xs : List Raw.Input) : Prop where
  heads : C.head=fun _=>0
  tape : ∀i z h,C.tape i z h=if i=port then Raw.alphabet.put (Fold.disk xs z) h else false

theorem raw_state (port : Fin k) (size : Term d) (v : Fin d→ℕ) (xs : List Raw.Input) (dim:size.eval v=xs.length)
    (C : Config q k 8) (init : Initial C port xs) (ctrl : Fin q→Bool) (reg : ctrl=C.register) :
    state ctrl (evaluated (sourceFields port size) v) (memory (bytes xs))=C:=by
  apply Config.mk.injEq .. |>.mpr
  exact ⟨reg,init.heads.symm,funext (fun i=>funext (fun z=>funext (fun h=>(field_source port size v xs dim i z h).trans (init.tape i z h).symm)))⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.raw_state
