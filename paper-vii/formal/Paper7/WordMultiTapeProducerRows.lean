import Paper7.WordMultiTapeProducerExecution
import Paper7.WordMultiTapeRecordMemory

/-! Record consumers execute every Boolean row on the same physical memory tape. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
open Guarded StreamCode Interpreter

theorem boolean_rows (G : Machine q (k+1) 8) (C : Config q (k+1) 8) (rs : List Row) (m : ℤ→Bool) (u : ℕ)
    (head : (run G C u).head (Fin.last k)=(file (rs.flatMap gate)).length)
    (data : ∀z j,(run G C u).tape (Fin.last k) z (Fin.castSucc j)=Printer.symbol (Streaming.sym empty (file (rs.flatMap gate)) z) j)
    (halt : G.table[code (read (run G C u))]=none) :
    ∃t,t≤u+8*(lines rs).length+13 ∧
      let R:=run (hardware G) (bootConfig C m) t
      (∀z,R.tape ((rear k).slot 3) z 0=rows 0 m rs z) ∧ (hardware G).table[code (read R)]=none := by
  let xs:=rs.flatMap gate
  have live : ∀x∈xs,x.instr≠.plain .halt:=by simpa [records,xs] using live_records rs []
  obtain ⟨t,ht,mem,_,_,stop⟩:=attached G C xs m u live head data halt
  have ops_eq : ops xs=(lines rs).map Cmd.plain:=Flat.accesses rs
  have work:=(Printer.relative_cost xs).1
  have bounds:=price_bound xs
  change (file xs).length≤2*(ops xs).length at work
  simp only [ops_eq,List.length_map] at ht work
  have v:=lines_value rs (fresh m) rfl
  have state : (Guarded.eval (ops xs) (fresh m)).mem=rows 0 m rs:=by rw [ops_eq,Guarded.ordinary];exact v.2.2.2.2.1
  refine ⟨t,by omega,fun z=>(mem z).trans (congrFun state z),stop⟩

end Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer.boolean_rows
