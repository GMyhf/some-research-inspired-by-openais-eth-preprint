import Paper7.NativeBinaryReverse
import Paper7.WordMultiTapeFormulaYield

namespace Paper7.NativeSignedChoiceFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation

def offset (w:Term k):Term (k+1):=(w.up.minus (.constant 1)).minus (ResidueSlices.index k)
def digit (w a b flag:Term k):Formula (k+1):=.choose (.bit flag.up)
  (.bit (a.up.plus (offset w))) (.bit (b.up.plus (offset w)))
def family (w a b flag dst:Term k):Family k:=
  .seq (ResidueSlices.paint w (dst.plus (.constant 1)) (digit w a b flag))
    (gateTemplate flag flag dst (fun bit _=>!bit))

theorem computed (w a b flag dst:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (X Y:ℕ)
    (af:a.eval v+w.eval v≤dst.eval v) (bf:b.eval v+w.eval v≤dst.eval v) (ff:flag.eval v<dst.eval v)
    (ax:view mem (a.eval v) (w.eval v)=BitStream.low (w.eval v) X [])
    (by_:view mem (b.eval v) (w.eval v)=BitStream.low (w.eval v) Y []):
    let out:=rows 0 mem ((family w a b flag dst).rows v)
    view out (dst.eval v) (w.eval v+1)=(!mem (flag.eval v))::
      (BitStream.low (w.eval v) (if mem (flag.eval v) then X else Y) []).reverse ∧
      ∀j:ℕ,j<dst.eval v→ out j=mem j:=by
  let f:=digit w a b flag
  let mid:=rows 0 mem ((ResidueSlices.paint w (dst.plus (.constant 1)) f).rows v)
  let out:=writeRow 0 mid (gate (flag.eval v) (flag.eval v) (dst.eval v) (fun bit _=>!bit))
  have loc (t:Term k) (j:ℕ):(t.up.plus (offset w)).eval (extend v j)=t.eval v+(w.eval v-1-j):=by
    simp only [offset,Term.plus,Term.minus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]
  have each_ (j:ℕ) (hj:j<w.eval v):f.Yields (extend v j) mem (dst.eval v+1)
      ((if mem (flag.eval v) then X else Y).testBit (w.eval v-1-j)):=by
    let p:Fin (w.eval v):=⟨w.eval v-1-j,by omega⟩
    have key:(Formula.bit flag.up).Yields (extend v j) mem (dst.eval v+1) (mem (flag.eval v)):=
      Formula.bit_yields _ _ _ (by rw [Term.lifted];omega) (by rw [Term.lifted])
    have left_:(Formula.bit (a.up.plus (offset w))).Yields (extend v j) mem (dst.eval v+1) (X.testBit p):=
      Formula.bit_yields _ _ _ (by rw [loc];omega) (by rw [loc];exact (low_at ..).mp ax p)
    have right_:(Formula.bit (b.up.plus (offset w))).Yields (extend v j) mem (dst.eval v+1) (Y.testBit p):=
      Formula.bit_yields _ _ _ (by rw [loc];omega) (by rw [loc];exact (low_at ..).mp by_ p)
    have h:=Formula.choose_yields _ _ _ key left_ right_
    cases bit:mem (flag.eval v) <;>simpa only [f,digit,bit,Bool.false_eq_true,if_false,if_true,p] using h
  obtain ⟨bits,old⟩:=ResidueSlices.painted w (dst.plus (.constant 1)) f v mem (fun j hj=>(each_ j hj).1)
  have body:view mid (dst.eval v+1) (w.eval v)=
      (BitStream.low (w.eval v) (if mem (flag.eval v) then X else Y) []).reverse:=by
    rw [view_ofFn,low_digits,NativePublicBinary.reverse_ofFn]
    apply congrArg List.ofFn
    funext i
    have h:=(bits i).trans (each_ i.val i.isLt).2
    simpa only [Fin.rev,Fin.val_mk,Nat.sub_sub,Nat.add_comm,Term.plus,Term.eval,Bin.eval] using h
  have tag:mid (flag.eval v)=mem (flag.eval v):=old _ (by change flag.eval v<dst.eval v+1;omega)
  have sign_:out (dst.eval v)=!mem (flag.eval v):=by simp only [out,gate_value,if_true,tag]
  have keep (j:ℕ) (hj:dst.eval v<j):out j=mid j:=by
    simp only [out,gate_value,if_neg (by omega:(j:ℤ)≠dst.eval v)]
  have body2:view out (dst.eval v+1) (w.eval v)=view mid (dst.eval v+1) (w.eval v):=by
    apply view_congr;intro j _;exact keep _ (by omega)
  have entire:view out (dst.eval v) (w.eval v+1)=(!mem (flag.eval v))::
      (BitStream.low (w.eval v) (if mem (flag.eval v) then X else Y) []).reverse:=by
    rw [view,sign_,body2,body]
  dsimp only
  simp only [family,Family.rows,rows_append,gateTemplate,rows]
  refine ⟨entire,?_⟩
  intro j hj
  change writeRow 0 mid (gate (flag.eval v) (flag.eval v) (dst.eval v) (fun bit _=>!bit)) j=mem j
  rw [gate_value,if_neg (by omega:(j:ℤ)≠dst.eval v)]
  exact old j (by change j<dst.eval v+1;omega)

end Paper7.NativeSignedChoiceFile
#print axioms Paper7.NativeSignedChoiceFile.computed
