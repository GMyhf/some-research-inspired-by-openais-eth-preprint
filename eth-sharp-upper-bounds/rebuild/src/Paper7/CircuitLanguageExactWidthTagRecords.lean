import Paper7.CircuitEncodingFile
import Paper7.CircuitOracleGateFile
import Paper7.CircuitOracleWitnessRowPlan

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open WordSimulation.MultiTape SharedCircuit Relativized Relativized.Gates

def rowList (B : ℕ):{n : ℕ}→Program (CircuitEncoding.Op (Fin w)) n→List Word
  | _,.empty=>[]
  | _,.push p op=>CircuitEncoding.Code.put B op::rowList B p
def header_ (B w g : ℕ):=Fields.unary B++CircuitEncoding.Code.field B w++CircuitEncoding.Code.field B g
def decorate (tag : Bool) (s : Word):Word:=if tag then false::s else s
def text (tag : Bool) (pre : Word) (xs : List Word) (tail : Word):=pre++xs.flatMap (decorate tag)++tail

theorem header_length (B w g : ℕ):(header_ B w g).length=3*B+1:=by
  simp only [header_,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length];omega
theorem decorate_length (tag : Bool) (r : Word):(decorate tag r).length=tag.toNat+r.length:=by cases tag <;>simp [decorate,Nat.add_comm]
theorem rows_length (B : ℕ) (p : Program (CircuitEncoding.Op (Fin w)) n):(rowList B p).length=n:=by
  induction p with | empty=>rfl | push p g ih=>simp only [rowList,List.length_cons,ih]
theorem bytes_length (B : ℕ) (p : Program (CircuitEncoding.Op (Fin w)) n) (r : Word) (inside:r∈rowList B p):r.length=6+2*B:=by
  induction p with
  | empty=>simp [rowList] at inside
  | push p op ih=>rcases List.mem_cons.mp inside with e|mem
                  · rw [e];exact CircuitEncoding.Code.put_length ..
                  · exact ih mem
theorem flattened (B : ℕ) (p : Program (CircuitEncoding.Op (Fin w)) n):(rowList B p).flatMap (decorate false)=CircuitEncoding.Code.block B p:=by
  induction p with | empty=>rfl | push p op ih=>simp only [rowList,List.flatMap_cons,decorate,Bool.false_eq_true,if_false,CircuitEncoding.Code.block,ih]

theorem uniform_length (R : ℕ) (xs : List Word) (tag : Bool) (len:∀r∈xs,r.length=R):
    (xs.flatMap (decorate tag)).length=xs.length*(tag.toNat+R):=by
  induction xs with
  | nil=>simp
  | cons r rs ih=>rw [List.flatMap_cons,List.length_append,decorate_length,len r (List.mem_cons_self ..),List.length_cons,Nat.succ_mul,
                        ih (fun q h=>len q (List.mem_cons_of_mem _ h)),Nat.add_comm]

theorem physical_bit (pre r tail : Word) (j : ℕ) (hit:j<r.length):
    Streaming.sym false (pre++(r++tail)) (pre.length+j:ℕ)=r[j]:=by
  simp only [Streaming.sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),Int.toNat_natCast,
    List.getElem?_append_right (show pre.length≤pre.length+j by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hit,List.getElem?_eq_getElem hit,Option.getD_some]

theorem row_digit (R : ℕ) (tag : Bool) (pre tail : Word) (xs : List Word) (i j : ℕ)
    (len:∀r∈xs,r.length=R) (row:i<xs.length) (col:j<R):
    Streaming.sym false (text tag pre xs tail) (pre.length+i*(tag.toNat+R)+tag.toNat+j:ℕ)=
      (xs[i])[j]'(by rw [len _ (List.getElem_mem row)];exact col):=by
  induction xs generalizing pre i with
  | nil=>simp at row
  | cons r rs ih=>
    have hr:=len r (List.mem_cons_self ..)
    have other:∀q∈rs,q.length=R:=fun q h=>len q (List.mem_cons_of_mem _ h)
    cases i with
    | zero=>
      simp only [Nat.zero_mul,Nat.add_zero,List.getElem_cons_zero]
      cases tag with
      | false=>simpa only [text,List.flatMap_cons,decorate,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.add_zero,List.append_assoc] using
          physical_bit pre r (rs.flatMap (decorate false)++tail) j (hr ▸ col)
      | true=>
        have h:=physical_bit (pre++[false]) r (rs.flatMap (decorate true)++tail) j (hr ▸ col)
        simpa only [text,List.flatMap_cons,decorate,if_true,List.length_append,List.length_singleton,List.append_assoc,
          List.singleton_append,Bool.toNat_true] using h
    | succ i=>
      have next:=ih (pre++decorate tag r) i other (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using row)
      simp only [List.getElem_cons_succ,text,List.flatMap_cons,List.append_assoc] at next ⊢
      rw [List.length_append,decorate_length,hr] at next
      simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using next

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.row_digit
