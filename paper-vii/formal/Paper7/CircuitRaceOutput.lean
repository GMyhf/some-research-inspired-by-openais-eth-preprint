import Paper7.CircuitRaceInitial
import Paper7.AlgebraPermissionExposedPairFilter

/-! Extract a complete output file from a halted candidate's actual
presence/data cells. This reads all recorded cells and preserves occupied
zero bits; it does not assume that the answer is already another input. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open PermissionExposedPairStream

theorem selected_printed:Prints cells selected:=by
  obtain ⟨D,o,A,e,clock⟩:=PermissionExposedPairFilter.physical
  refine ⟨D,o,PermissionExposedPairFilter.result,A,e,clock,?_⟩
  intro xs
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (PermissionExposedPairFilter.content xs))

theorem selected_from_getD (xs:List Cell) (ys:Word)
    (same:∀n,xs.getD n blank=(ys.map (fun b=>(true,b))).getD n blank):selected xs=ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>rfl
    | cons b bs=>have impossible:=congrArg Prod.fst (same 0);cases impossible
  | cons a xs ih=>
    cases ys with
    | nil=>
      have head:a=blank:=same 0
      have tail:∀n,xs.getD n blank=([].map (fun b=>(true,b))).getD n blank:=fun n=>same (n+1)
      rw [head,selected,List.flatMap_cons,show blank.1=false from rfl]
      exact ih [] tail
    | cons b bs=>
      have head:a=(true,b):=same 0
      have tail:∀n,xs.getD n blank=(bs.map (fun b=>(true,b))).getD n blank:=fun n=>same (n+1)
      change (if a.1 then [a.2] else [])++selected xs=b::bs
      rw [head,if_pos rfl,ih bs tail];rfl

def Configuration.output (s:Configuration q k) (o:Fin k):Word:=
  selected ((s.tapes o).now::(s.tapes o).right)

theorem Configuration.output_printed (o:Fin k):
    Prints (Configuration.file (q:=q) (k:=k)) (fun s=>s.output o):=by
  have source:Prints (Configuration.file (q:=q) (k:=k)) (fun s=>cells ((s.tapes o).now::(s.tapes o).right)):=
    (Configuration.tape_file o).then_ ((copy Tape.file).second.reindex (fun s:Configuration q k=>s.tapes o))
  exact source.then_ (selected_printed.reindex (fun s:Configuration q k=>(s.tapes o).now::(s.tapes o).right))

theorem Configuration.output_correct {C:Config q k 2} {s:Configuration q k} (o:Fin k) (ys:Word)
    (rep:Represents C s) (home:C.head o=0)
    (out:∀z b,C.tape o z b=Relativized.RawWriter.sourceCell (Fields.word ys) z b):s.output o=ys:=by
  apply selected_from_getD
  intro n
  have cell_at:((s.tapes o).now::(s.tapes o).right).getD n blank=(s.tapes o).at n:=by
    cases n <;>rfl
  have bits (b:Fin 2):glyph (((s.tapes o).now::(s.tapes o).right).getD n blank) b=
      glyph ((ys.map (fun v=>(true,v))).getD n blank) b:=by
    rw [cell_at]
    have observed:=rep.2 o (n:ℤ) b
    rw [home,zero_add,out] at observed
    have original:=marked_cell ys n b
    rw [marked,appended_blank] at original
    exact observed.symm.trans original.symm
  exact Prod.ext (bits 1) (bits 0)

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Configuration.output_printed
#print axioms Paper7.CircuitRace.Configuration.output_correct
