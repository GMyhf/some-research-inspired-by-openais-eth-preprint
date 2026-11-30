import Paper7.OrdinaryMenuVariableHeader
import Paper7.NativePublicNumberFiles

/-! Read declared names and rows at the original advertised width. The
polynomial cap for unused variables is measured on the supplied file,
including its actual pointer width and every unconsumed byte. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open PermissionIndexedFile CircuitEncoding.Code CircuitLanguages CircuitLanguages.Preparation
open MainUniform Numbers
attribute [local irreducible] Prints Computes

theorem splitMeasured {X:Type} {s:X→Files.Word} (a b:X→Files.Word)
    (written:Prints s (fun x=>a x++b x)) (size_:Num s (fun x=>(a x).length)):
    Prints s (fun x=>pair (a x) (b x)):=
  (size_.both written).then_ (splitAt_ a b (fun x=>tally (a x).length)
    (fun _=>by simp only [tally,List.length_replicate]))

def body (v:View):Files.Word:=PermissionIndexedFile.clauses v.B v.p.F++v.tail

theorem read_fields:Prints input (fun v=>field v.B v.p.n) ∧
    Prints input (fun v=>field v.B v.p.m) ∧ Prints input body:=by
  let n:=fun v:View=>field v.B v.p.n
  let m:=fun v:View=>field v.B v.p.m
  have head:Prints input (fun v=>Fields.unary v.B++rest v):=by
    apply (copy input).congr
    intro v
    simp only [input,wide,Fields.unary,rest,CNFPad.Job.m,List.append_assoc]
  have data_:Prints input (fun v=>n v++(m v++body v)):=by
    apply (head.then_ (unaryTail View.B rest)).congr
    intro v
    simp only [rest,n,m,body,List.append_assoc]
  have first:=splitMeasured n (fun v=>m v++body v) data_
    (header_width.congr (fun v=>congrArg tally (field_length v.B v.p.n).symm))
  have second:=splitMeasured m body first.second
    (header_width.congr (fun v=>congrArg tally (field_length v.B v.p.m).symm))
  exact ⟨first.first,second.first,second.second⟩

theorem row_bound (v:View):v.p.m≤(input v).length:=by
  simp only [input,wide,List.length_append,PermissionIndexedFile.clause_length,CNFPad.Job.m]
  omega

theorem row_count:Num input (fun v=>v.p.m):=by
  have val (v:View):BinaryIndex.value (field v.B v.p.m)=v.p.m:=BinaryIndex.field_val _ _ v.rows
  exact (CNFPad.bounded_number input _ (fun v=>(input v).length) read_fields.2.1 (copy input).length_
    (fun v=>(val v).le.trans (row_bound v))).congr (fun v=>congrArg tally (val v))

structure BoundedView (C e:ℕ) where
  view:View
  bound:view.p.n≤C*((input view).length+1)^e

namespace BoundedView
variable {C e:ℕ}
def raw (x:BoundedView C e):=input x.view

private theorem lengthPower {X:Type} (s:X→Files.Word) (d:ℕ):
    Num s (fun x=>((s x).length+1)^d):=by
  induction d with
  | zero=>simpa only [pow_zero] using (constant s (tally 1))
  | succ d ih=>simpa only [pow_succ] using NativePublicNumbers.mul s _ _ ih (copy s).length_.successor

theorem variable_count:Num (raw (C:=C) (e:=e)) (fun x=>x.view.p.n):=by
  let S:=raw (C:=C) (e:=e)
  have cap:=NativePublicNumbers.scale S C _ (lengthPower S e)
  have val (x:BoundedView C e):BinaryIndex.value (field x.view.B x.view.p.n)=x.view.p.n:=
    BinaryIndex.field_val _ _ x.view.names
  exact (CNFPad.bounded_number S _ _ (read_fields.1.reindex BoundedView.view) cap
    (fun x=>(val x).le.trans x.bound)).congr (fun x=>congrArg tally (val x))

theorem canonical_width:Num (raw (C:=C) (e:=e)) (fun x=>x.view.p.b):=by
  let S:=raw (C:=C) (e:=e)
  apply NativePublicNumbers.logarithm_from S (fun x=>x.view.p.n+x.view.p.m+1) (fun _=>Nat.zero_lt_succ _)
  exact (variable_count.tallyAdd (row_count.reindex BoundedView.view)).successor

end BoundedView
#print axioms read_fields
#print axioms row_count
#print axioms BoundedView.variable_count
#print axioms BoundedView.canonical_width
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
