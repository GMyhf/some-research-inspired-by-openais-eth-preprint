import Paper7.CircuitLanguageTrackEmission

/-! A fixed row family emits a variable number of output bits. Each
selected data address is paired with an actual validity address in
computed RAM. Masked-out slots never advance the physical file head. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter RecordSource
structure Selection (k : ℕ) where
  count : Term k
  active : Term (k+1)
  value : Term (k+1)
def Selection.pairs (s : Selection k) (v : Fin k→ℕ):=
  (List.range (s.count.eval v)).map (fun i=>(s.active.eval (extend v i),s.value.eval (extend v i)))
def Selection.printer (s : Selection k):Printer Sym k:=
  forBound s.count (append (fetch s.active (.plain .loadA)) (fetch s.value .emitIf))
def text (F : Family k) (s : Selection k):=append F.recordPrinter s.printer
def result (F : Family k) (s : Selection k) (v : Fin k→ℕ) (m : ℤ→Bool):=
  Guarded.fields (rows 0 m (F.rows v)) 0 (s.pairs v)

theorem file_written (F : Family k) (s : Selection k) (v : Fin k→ℕ):
    (text F s).text v=file (records (F.rows v) (s.pairs v)):=by
  change F.recordPrinter.text v++s.printer.text v=_ 
  rw [F.record_file]
  unfold Selection.printer
  rw [repeated]
  simp only [append,CounterCode.Stmt.Emitter.fetched,records,file,List.flatMap_append,Selection.pairs,List.flatMap_map]
  congr 1
  generalize List.range (s.count.eval v)=indices
  induction indices with
  | nil=>rfl
  | cons i is ih=>simp only [List.flatMap_cons,List.flatMap_append,output,List.flatMap_nil,List.append_nil,ih,List.append_assoc]

theorem emitted (rs : List Row) (ps : List (ℕ×ℕ)) (m : ℤ→Bool):
    let s:=Guarded.eval (StreamCode.ops (records rs ps)) (fresh m)
    let bs:=Guarded.fields (rows 0 m rs) 0 ps
    s.out=bs.length ∧ ∀i : Fin bs.length,s.stream i.val=bs.get i:=by
  dsimp only
  rw [show StreamCode.ops (records rs ps)=Guarded.program rs ps from expands ..,Guarded.program,Guarded.eval_append,Guarded.ordinary]
  let S:=Interpreter.eval (lines rs) (fresh m)
  obtain ⟨_,p,o,a,values,_⟩:=lines_value rs (fresh m) rfl
  change S.ptr=0 at p;change S.out=0 at o;change S.mem=rows 0 m rs at values
  obtain ⟨_,_,head,_,data⟩:=Guarded.driver_value ps S a
  constructor
  · rw [head,o,p,values,zero_add]
  · intro i;rw [data,o,p,values];simpa only [zero_add] using paste_at 0 S.stream (Guarded.fields (rows 0 m rs) 0 ps) i

theorem physical (F : Family k) (s : Selection k):∃C e : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∀m : ℤ→Bool,
    ∃t,t≤C*(N+1)^e ∧ let P:=text F s;let R:=run (FamilyDecision.hardware P) (FamilyDecision.boot P v m) t
      let xs:=result F s v m;let port:=FamilyDecision.slot P 4
      R.head port=xs.length ∧ (∀i : Fin xs.length,R.tape port i.val 0=xs.get i) ∧
        (FamilyDecision.hardware P).table.get (code (read R))=none:=by
  let P:=text F s
  let fee : Fee:=.add (.mul (.fixed 8) (.add (.add .input P.fee) (.fixed 2))) (.fixed 13)
  obtain ⟨C,e,growth⟩:=fee.polynomial
  refine ⟨C,e,?_⟩;intro v N bound m
  obtain ⟨u,hu,_,end_,data,stop⟩:=ordinary P RecordSource.Printer.symbol StreamCode.empty StreamCode.physical_blank v N bound
  rw [file_written] at end_ data
  let G:=FamilyDecision.producer P
  let A:=FamilyDecision.seed P v
  let xs:=records (F.rows v) (s.pairs v)
  have reach_:=(reach G A u (Fin.last (k+P.scratch))).2
  change (run G A u).head (Fin.last (k+P.scratch))≤0+(u:ℤ) at reach_
  change (run G A u).head (Fin.last (k+P.scratch))=(file xs).length at end_
  rw [end_] at reach_
  have len : (file xs).length≤u:=by omega
  have ticks:=(size_cost xs).2
  change (StreamCode.ops xs).length≤2*(file xs).length at ticks
  have price:=StreamCode.price_bound xs
  obtain ⟨t,ht,_,out,bits,finish⟩:=Physical.Producer.attached G A xs m u (StreamCode.live_records _ _) end_ data stop
  obtain ⟨head,content⟩:=emitted (F.rows v) (s.pairs v) m
  refine ⟨t,?_,out.trans head,fun i=>(bits i.val).trans (content i),finish⟩
  apply le_trans _ (growth N)
  change t≤8*(N+P.fee.eval N+2)+13
  omega

end Paper7.CircuitLanguages.Preparation.FamilyFile
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.physical

