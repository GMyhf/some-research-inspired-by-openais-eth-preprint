import Paper7.PermissionFixedTotalCircuit
import Paper7.PermissionFixedShapePrinter
import Paper7.CircuitLanguageDecoderTape

/-! A single ordinary transducer generates the complete named fixed circuit
from the two public size fields. Its clock includes all intermediate I/O. -/
namespace Paper7.PermissionFixedTotalPrinter
open PermissionFixedShapeCircuit (v inputs_ result_)
open PermissionFixedTotalCircuit WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
def file (C e s:ℕ):=Fields.word (CircuitEncoding.Code.write (named C e s))
theorem ordinary (C e:ℕ):∃M:Decider,∃o:Fin M.k,∃K d:ℕ,∀s,
    let L:=(PermissionFixedShapePrinter.source s).1
    Decoder.At M o (PermissionFixedShapePrinter.source s) (file C e s) (K*(L+1)^d) ∧ (file C e s).1≤K*(L+1)^d:=by
  obtain ⟨A,i,f,U,h,run_,same⟩:=NativeFamilyClosedQuery.binary_printed F (by decide) inputs_ result_ C e
  obtain ⟨P,o,T,q,write_⟩:=ExactWidth.Named.translator
  let budget:=fun z:ℕ=>z+(U*(z+1)^h+1+T*(z+U*(z+1)^h+1)^q)
  have bound:PolyBound budget:=by
    unfold budget
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,d,price⟩:=bound
  refine ⟨call A i P,slot i o,K,d,?_⟩;intro s
  let x:=PermissionFixedShapePrinter.source s;let y:=NativeBoolean.BinaryCode.query (query C e s);let L:=x.1
  have first:Decoder.At A i x y (U*(L+1)^h):=by
    have a:=run_ x
    have spell:f x=y:=same (v s) []
    change Decoder.At A i x (f x) _ at a;rwa [spell] at a
  have second:Decoder.At P o y (file C e s) (T*(y.1+1)^q):=
    write_ (query C e s) (NativeFamilyClosedQuery.valid F inputs_ result_ C e (v s) [])
  have through:=Decoder.thenAt first second
  have small:y.1≤L+U*(L+1)^h:=Decoder.size first
  have hi:T*(y.1+1)^q≤T*(L+U*(L+1)^h+1)^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have total:L+(U*(L+1)^h+1+T*(y.1+1)^q)≤budget L:=by dsimp [budget];omega
  obtain ⟨t,ht,ok⟩:=through
  refine ⟨⟨t,?_,ok⟩,(Decoder.size (Decoder.thenAt first second)).trans (total.trans (price L))⟩
  exact (ht.trans (Nat.le_add_left _ L)).trans (total.trans (price L))

#print axioms ordinary
end Paper7.PermissionFixedTotalPrinter
