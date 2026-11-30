import Paper7.NormalBarrierTracePhysicalScale
import Paper7.NativeDfsFileAlgebra
import Mathlib.Data.Nat.Size

/-! Compute the significant size of an arbitrary little-endian word
whose data, including leading occupied zero cells, are the only input.
No loop is bounded by the numeric value of the word. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile NativeBinary
open NativePhysicalSlots.Stream PermissionBareRecordRelation PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open QuadraticVerifier.RankReduction.Physical.Walsh
attribute [local instance] Classical.propDecidable

theorem above (n B i:ℕ) (fits:n<2^B):
    (∃j<B,i≤j ∧ n.testBit j=true)↔i<n.size:=by
  rw [Nat.lt_size];constructor
  · rintro ⟨j,_,le,h⟩;by_contra! no
    have lt:n<2^j:=no.trans_le (Nat.pow_le_pow_right (by decide) le)
    rw [Nat.testBit_lt_two_pow lt] at h;contradiction
  · intro hi;by_contra! missing
    have clear (j:ℕ) (ge:i≤j):n.testBit j=false:=by
      by_cases lt:j<B
      · exact Bool.eq_false_iff.mpr (fun h=>missing j lt ge h)
      · exact Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (Nat.not_lt_of_ge hi) (Nat.lt_pow_two_of_testBit n clear)

def total:Term 1:=.var 0
def high:Rel 2:=.ex total.up (.and (.pure_ (less index.up (index.plus (.constant 1)))) (.read index))
def program:Plan 1:=times total (.guard_ high (put yes))

theorem written (B n:ℕ) (cap:n<2^B):
    let xs:=mask B n;let v:=fun _:Fin 1=>xs.length
    text_ (xs.length+1) (memory xs) (xs.length+1) program v=tally n.size:=by
  let xs:=mask B n;let m:=memory xs;let v:=fun _:Fin 1=>B
  have len:xs.length=B:=size ..
  have val:view m 0 B=mask B n:=by have h:=memory_view xs;rw [len] at h;exact h
  have info (j:ℕ) (hj:j<B):m (j:ℕ)=n.testBit j:=by simpa only [Nat.zero_add] using (bit_view m 0 B n).mp val ⟨j,hj⟩
  have checked (i:ℕ):high.holds (extend v i) m (B+1)↔i<n.size:=by
    apply Iff.trans _ (above n B i cap)
    change (∃j<total.up.eval (extend v i),(less index.up (index.plus (.constant 1))).holds (extend (extend v i) j) ∧
      index.eval (extend (extend v i) j)<B+1 ∧ m (index.eval (extend (extend v i) j))=true)↔_
    simp only [Term.lifted,less_,index_value]
    constructor
    · rintro ⟨j,hj,le,_,b⟩
      exact ⟨j,hj,by change i<j+1 at le;omega,(info j hj).symm.trans b⟩
    · rintro ⟨j,hj,le,b⟩
      exact ⟨j,hj,by change i<j+1;omega,by omega,(info j hj).trans b⟩
  have each_ (i:ℕ):text_ (B+1) m (B+1) (.guard_ high (put yes)) (extend v i)=if i<n.size then [true] else []:=by
    change (if high.holds (extend v i) m (B+1) then text_ _ _ _ (put yes) _ else [])=_
    rw [propext (checked i),one_];simp only [yes_,decide_true]
  change text_ (xs.length+1) m (xs.length+1) program (fun _=>xs.length)=_
  rw [len];change text_ (B+1) m (B+1) (times total (.guard_ high (put yes))) v=_
  rw [repeat_ _ _ _ _ _ _ (by change B≤B+1;omega)]
  change (List.range B).flatMap _=_
  have sz:n.size≤B:=Nat.size_le.mpr cap
  have split:List.range B=List.range n.size++(List.range (B-n.size)).map (n.size+·):=by
    conv_lhs=>rw [show B=n.size+(B-n.size) by omega,List.range_add]
  rw [split,List.flatMap_append,List.flatMap_map]
  have first:(List.range n.size).flatMap (fun i=>text_ (B+1) m (B+1) (.guard_ high (put yes)) (extend v i))=
      (List.range n.size).flatMap (fun _=>[true]):=by
    apply List.flatMap_congr;intro i hi;rw [each_,if_pos (List.mem_range.mp hi)]
  have rest:(List.range (B-n.size)).flatMap (fun i=>text_ (B+1) m (B+1) (.guard_ high (put yes)) (extend v (n.size+i)))=[]:=by
    apply List.flatMap_eq_nil_iff.mpr;intro i _;rw [each_,if_neg (by omega)]
  rw [first,rest,List.append_nil,←List.map_eq_flatMap,List.map_const',List.length_range];rfl

theorem significant {α:Type} (s:α→Word) (B n:α→ℕ) (fits:∀x,n x<2^B x)
    (word_:Prints s (fun x=>mask (B x) (n x))):Prints s (fun x=>tally (n x).size):=
  word_.then_ (primitive _ _ program (fun x=>written (B x) (n x) (fits x)))
end Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize.significant

