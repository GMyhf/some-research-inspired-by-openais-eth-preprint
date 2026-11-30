import Paper7.NativeFamilySeed
import Paper7.WordMultiTapeUnmaskedFile

/-! A fixed row family emits its result as one physical bit. The true
output head is exactly one at the halt, so a subsequent finite control
can move left once and test the result, irrespective of its value. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyDecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter RecordSource

def text (F : Family k):=append F.recordPrinter (fetch (.constant 0) (.plain .emit))
def jobs (F : Family k) (v : Fin k→ℕ):=Flat.OutputFile.records (F.rows v) [0]
theorem text_file (F : Family k) (v : Fin k→ℕ) : (text F).text v=file (jobs F v):=by
  simp only [text,append,F.record_file,CounterCode.Stmt.Emitter.fetched,jobs,Flat.OutputFile.records,List.map_cons,List.map_nil,file,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

def producer (P : Printer Sym k):=UnaryLoader.fromUnary (sourceCode P) RecordSource.Printer.symbol StreamCode.empty
def seed (P : Printer Sym k) (v : Fin k→ℕ):=UnaryLoader.input (b:=6) (sourceCode P) (rawValues P.scratch v)
def hardware (P : Printer Sym k):=Physical.Producer.hardware (producer P)
def boot (P : Printer Sym k) (v : Fin k→ℕ) (m : ℤ→Bool):=Physical.Producer.bootConfig (seed P v) m
def slot (P : Printer Sym k) (i : Fin 5):=(Physical.Producer.rear (k+P.scratch)).slot i

theorem seed_heads (P : Printer Sym k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (boot P v m).head=fun _=>0:=by
  funext i
  simp only [boot,seed,Physical.Producer.bootConfig,Sequential.leftState,WordSimulation.MultiTape.Placement.fill,
    Physical.Producer.front,Placement.Layout.prefix,UnaryLoader.input,UnaryLoader.raw,Physical.Producer.background]
  split <;> rfl

theorem seed_cells (P : Printer Sym k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (i : Fin (k+P.scratch+5)) (z : ℤ) (j : Fin 8) :
    (boot P v m).tape i z j=
      if h:i.val<k then if j=Fin.last 7 then UnaryLoader.bit (v ⟨i.val,h⟩) z else false
      else if i.val=k+P.scratch+3 ∧ j=0 then m z else false := by
  simp only [boot,seed,Physical.Producer.bootConfig,Sequential.leftState,WordSimulation.MultiTape.Placement.fill,
    Physical.Producer.front,Placement.Layout.prefix,Physical.Producer.allTracks,Placement.Layout.refl,UnaryLoader.input]
  by_cases owns : i.val<k+P.scratch+1
  · simp only [dif_pos owns];rw [Family.unary_tape]
    by_cases param : i.val<k
    · have fits : i.val<k+P.scratch:=by omega
      simp only [dif_pos fits,rawValues,dif_pos param]
    · have outside : ¬(i.val=k+P.scratch+3 ∧ j=0):=by omega
      rw [dif_neg param,if_neg outside];split
      · simp only [rawValues,dif_neg param,UnaryLoader.bit];simp
      · rfl
  · simp only [dif_neg owns,Physical.Producer.background];rw [dif_neg (by omega : ¬i.val<k)]

theorem emitted (rs : List Row) (m : ℤ→Bool) :
    let xs:=Flat.OutputFile.records rs [0]
    let s:=Guarded.eval (StreamCode.ops xs) (fresh m)
    s.out=1 ∧ s.stream 0=rows 0 m rs 0:=by
  dsimp only
  rw [show StreamCode.ops (Flat.OutputFile.records rs [0])=(booleanProgram rs [0]).map Guarded.Cmd.plain from Flat.OutputFile.expansion ..,Guarded.ordinary]
  let z:=Interpreter.eval (lines rs) (fresh m)
  obtain ⟨_,ptr,out,on_,cells,_⟩:=lines_value rs (fresh m) rfl
  change z.ptr=0 at ptr;change z.out=0 at out;change z.stopped=false at on_;change z.mem=rows 0 m rs at cells
  rw [booleanProgram,eval_append,emits_value [0] z on_]
  simp [out,ptr,cells,paste]

theorem physical_bit (F : Family k) : ∃C e : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∀m : ℤ→Bool,
    ∃t,t≤C*(N+1)^e ∧ let R:=run (hardware (text F)) (boot (text F) v m) t
      R.head (slot (text F) 4)=1 ∧ R.tape (slot (text F) 4) 0 0=rows 0 m (F.rows v) 0 ∧
        (hardware (text F)).table.get (code (read R))=none:=by
  let P:=text F
  let fee : Fee:=.add (.mul (.fixed 8) (.add (.add .input P.fee) (.fixed 2))) (.fixed 13)
  obtain ⟨C,e,growth⟩:=fee.polynomial
  refine ⟨C,e,?_⟩;intro v N bound m
  obtain ⟨u,hu,_,end_,data,stop⟩:=ordinary P RecordSource.Printer.symbol StreamCode.empty StreamCode.physical_blank v N bound
  rw [show P.text v=file (jobs F v) from text_file ..] at end_ data
  let G:=producer P
  let A:=seed P v
  let xs:=jobs F v
  have reach_:=(reach G A u (Fin.last (k+P.scratch))).2
  change (run G A u).head (Fin.last (k+P.scratch))≤0+(u:ℤ) at reach_
  change (run G A u).head (Fin.last (k+P.scratch))=(file xs).length at end_
  rw [end_] at reach_
  have len : (file xs).length≤u:=by omega
  have ticks:=(size_cost xs).2
  change (StreamCode.ops xs).length≤2*(file xs).length at ticks
  have price:=StreamCode.price_bound xs
  obtain ⟨t,ht,_,out,bits,finish⟩:=Physical.Producer.attached G A xs m u (Flat.OutputFile.live (F.rows v) [0]) end_ data stop
  obtain ⟨one,answer⟩:=emitted (F.rows v) m
  refine ⟨t,?_,out.trans one,(bits 0).trans answer,finish⟩
  apply le_trans _ (growth N)
  change t≤8*(N+P.fee.eval N+2)+13
  omega

end Paper7.CircuitLanguages.Preparation.FamilyDecision
#print axioms Paper7.CircuitLanguages.Preparation.FamilyDecision.physical_bit

