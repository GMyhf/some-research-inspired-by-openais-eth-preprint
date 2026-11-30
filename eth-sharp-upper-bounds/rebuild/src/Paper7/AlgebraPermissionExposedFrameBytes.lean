import Paper7.AlgebraPermissionExposedReplyFrame
import Paper7.AlgebraPermissionExposedWriting
import Paper7.NativeBinaryPrefixMemory

/-! Fixed-capacity reply frames contain the complete returned file
itself. A second bit in each cell records whether the original stream
was still present, including the final unoccupied cell. -/
namespace Paper7.PermissionExposedFrameBytes
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation PermissionExposedReplyFrame PermissionExposedPublicPowers

def bytes (S:ℕ) (xs:List Bool):List Bool:=List.ofFn (fun i:Fin (2*(S+1))=>
  if i.val%2=0 then decide (i.val/2<xs.length) else (xs[i.val/2]?).getD false)
theorem length_ (S:ℕ) (xs:List Bool):(bytes S xs).length=2*(S+1):=List.length_ofFn

theorem observed (S k a:ℕ) (x:Word (k+1)) (m:ℤ→Bool) (bound:k+1≤S)
    (stored:view m a (2*(S+1))=bytes S (encode (k+1) x)):Seen a S k x m:=by
  let w:=k+1;let xs:=encode w x
  have len:xs.length=k+1:=by simp only [xs,w,encode,BitStream.low_length,List.length_nil,Nat.add_zero]
  rw [view_ofFn,bytes,List.ofFn_inj] at stored
  constructor
  · intro j hj
    have e:=congrFun stored ⟨2*j,by omega⟩
    change m (a+2*j:ℕ)=(if (2*j)%2=0 then decide (2*j/2<xs.length) else _) at e
    simpa only [headAt,Nat.mul_mod_right,show 2*j/2=j by omega,ite_true,len] using e
  · intro j hj
    have e:=congrFun stored ⟨2*j+1,by omega⟩
    change m (a+(2*j+1):ℕ)=(if (2*j+1)%2=0 then decide ((2*j+1)/2<xs.length) else (xs[(2*j+1)/2]?).getD false) at e
    have pos:(2*j+1)%2≠0:=by omega
    rw [if_neg pos,show (2*j+1)/2=j by omega,List.getElem?_eq_getElem (by omega:j<xs.length)] at e
    simp only [xs,w,encode,low_digits,List.getElem_ofFn,Option.getD_some] at e
    simpa only [headAt,Nat.add_assoc] using e

def index_ (d:ℕ):Term (d+1):=ResidueSlices.index d
def destination (a i:Term d):=headT a i
def emitCell (a src n i:Term d):Family d:=
  let out:=destination a i;let datum:=dataT a i
  let head:=fun tag=>PermissionExposedWriting.single out out (fun _=>tag)
  .branch ((inc i).minus n) (.constant 0)
    (.seq (head true) (PermissionExposedWriting.single (src.plus i) datum id))
    (.seq (head false) (PermissionExposedWriting.single datum datum (fun _=>false)))
def family (a src n S:Term d):Family d:=.each (inc S) (emitCell a.up src.up n.up (index_ d))
def block (xs:List Bool) (i:ℕ):List Bool:=[decide (i<xs.length),(xs[i]?).getD false]

end Paper7.PermissionExposedFrameBytes
