import Paper7.OrdinaryMenuParsedFields
import Paper7.NormalBarrierQuotientFoldFiles
import Paper7.AlgebraPermissionExposedInputFile

/-! An ordinary cursor on a successfully parsed original file. Starting
immediately after its two variable-width header fields, consume exactly
the preceding rows, including empty rows, before inspecting the requested
row. Its unconsumed input shrinks at every step. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.Cursor
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle WordClass.Physical
open PermissionIndexedFile CircuitEncoding.Code CircuitLanguages DefinitionalCNF
open NormalBarrier.QuotientRecovery MainUniform Numbers
attribute [local irreducible] Prints Computes

abbrev Row:=(v:View)×Fin v.p.m
def src (r:Row):=pair (input r.1) (tally r.2.val)
def tailAt (r:Row) (j:ℕ):=PermissionIndexedFile.clauses r.1.B (r.1.p.F.drop j)++r.1.tail
def acc (r:Row) (j:ℕ):=pair (tally r.1.B) (tailAt r j)
def ticks (r:Row):List Files.Word:=List.replicate r.2.val []

theorem tick_frames (n:ℕ):FoldFiles.frames (List.replicate n ([]:Files.Word))=List.replicate n false:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ,FoldFiles.frames,List.replicate_succ,ih]
    rfl

private theorem tick_file:Prints src (fun r=>FoldFiles.frames (ticks r)):=by
  apply ((copy src).second.then_ (substitute (fun r:Row=>tally r.2.val) (fun _=>[false]))).congr
  intro r
  rw [ticks,tick_frames]
  simp only [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate]

abbrev Step:=FoldFiles.Live ticks
def here (u:Step):Fin u.1.1.p.m:=⟨u.2.val,by
  have before:u.2.val<u.1.2.val:=by simpa only [ticks,List.length_replicate] using u.2.isLt
  exact before.trans u.1.2.isLt⟩
def clause (u:Step):Clause (Fin u.1.1.p.n):=u.1.1.p.F[here u]
def literals_ (u:Step):=literals u.1.1.B (clause u)
def next_ (u:Step):=tailAt u.1 (u.2.val+1)

theorem pieces (u:Step):tailAt u.1 u.2.val=
    Fields.unary (clause u).length++(literals_ u++next_ u):=by
  have split:u.1.1.p.F.drop u.2.val=clause u::u.1.1.p.F.drop (u.2.val+1):=
    (List.getElem_cons_drop (here u).isLt).symm
  change PermissionIndexedFile.clauses u.1.1.B (u.1.1.p.F.drop u.2.val)++_=_
  rw [split,PermissionIndexedFile.clauses]
  simp only [Fields.unary,literals_,next_,tailAt,List.append_assoc]

theorem advance:Computes (FoldFiles.ask ticks acc) (FoldFiles.got ticks acc):=by
  let S:=FoldFiles.ask ticks acc
  have old:= (copy S).second
  have width:Num S (fun u:Step=>u.1.1.B):=old.first
  have window:Prints S (fun u=>Fields.unary (clause u).length++(literals_ u++next_ u)):=old.second.congr pieces
  have arity:=window.then_ (unaryHead (fun u=>(clause u).length) (fun u=>literals_ u++next_ u))
  have words:=window.then_ (unaryTail (fun u=>(clause u).length) (fun u=>literals_ u++next_ u))
  have bytes:Num S (fun u=>(literals_ u).length):=
    (Capped.totalize (mul arity.computes width.successor.computes)).congr
      (fun u=>congrArg tally (literal_length u.1.1.B (clause u)).symm)
  exact (width.both (splitMeasured literals_ next_ words bytes).second).computes

theorem tail_bound (r:Row) (j:ℕ):(tailAt r j).length≤(tailAt r 0).length:=by
  let F:=r.1.p.F
  let B:=r.1.B
  have all_:PermissionIndexedFile.clauses B F=
      PermissionIndexedFile.clauses B (F.take j)++PermissionIndexedFile.clauses B (F.drop j):=by
    simp only [PermissionExposedInputFile.rows_eq,←List.flatMap_append,List.take_append_drop]
  have bound:(PermissionIndexedFile.clauses B (F.drop j)).length≤(PermissionIndexedFile.clauses B F).length:=by
    rw [all_,List.length_append]
    omega
  simpa only [tailAt,List.drop_zero,List.length_append,Nat.add_le_add_iff_right] using bound

theorem row_file:Prints src (fun r=>tailAt r r.2.val):=by
  have fold:=FoldFiles.polynomial ticks acc advance 1 1 (by
    intro r j _
    have le:=tail_bound r j
    simp only [acc,FoldFiles.base,NativeDfsLeaf.Product.pair_size,pow_one,one_mul]
    omega)
  have init:Prints src (FoldFiles.base ticks acc):=by
    let width:Num src (fun r=>r.1.B):=(copy src).first.then_ (header_width.reindex Sigma.fst)
    have raw:Prints src (fun r=>tailAt r 0):=by
      apply ((copy src).first.then_ (read_fields.2.2.reindex Sigma.fst)).congr
      intro r
      simp only [Function.comp_apply,body,tailAt,List.drop_zero]
    exact tick_file.both (width.both raw)
  apply (Capped.totalize (init.computes.then_ fold)).second.congr
  intro r
  rw [ticks,List.length_replicate]

def saved (r:Row):=literals r.1.B r.1.p.F[r.2]++tailAt r (r.2.val+1)
theorem at_row (r:Row):tailAt r r.2.val=Fields.unary r.1.p.F[r.2].length++saved r:=by
  change PermissionIndexedFile.clauses r.1.B (r.1.p.F.drop r.2.val)++_=_
  rw [←List.getElem_cons_drop r.2.isLt,PermissionIndexedFile.clauses]
  simp only [saved,tailAt,Fields.unary,List.append_assoc,Fin.getElem_fin]

theorem arity:Num src (fun r=>r.1.p.F[r.2].length):=
  (row_file.congr at_row).then_ (unaryHead (fun r:Row=>r.1.p.F[r.2].length) saved)
theorem after_arity:Prints src saved:=
  (row_file.congr at_row).then_ (unaryTail (fun r:Row=>r.1.p.F[r.2].length) saved)

#print axioms advance
#print axioms row_file
#print axioms arity
#print axioms after_arity
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.Cursor
