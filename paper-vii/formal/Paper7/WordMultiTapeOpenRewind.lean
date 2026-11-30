import Paper7.WordMultiTapeRewindWindow
import Paper7.WordMultiTapeStreamCompile

/-! Rewind an append head at the first blank following a file, using the
left blank as a sentinel. No file length enters the finite control. -/
namespace Paper7.WordSimulation.MultiTape.RewindWindow

def openEntry (C : Config q k b) := (⟨glyph .skip,C.head,C.tape⟩ : Config 2 k b)

theorem open_recover (C : Config q k b) (i : Fin k) (blank : (Fin b→Bool)→Bool) (n : ℕ)
    (atEnd : C.head i=n) (body : ∀j,j<n→blank (C.tape i (j:ℕ))=false) (left : blank (C.tape i (-1))=true) :
    let R:=run (machine i blank) (openEntry C) (n+2)
    R=frame C i .done 0 ∧ (machine i blank).table[code (read R)]=none := by
  have src : openEntry C=frame C i .skip n:=by
    apply Config.mk.injEq .. |>.mpr
    exact ⟨rfl,funext (fun j=>by by_cases e : j=i <;> simp_all),rfl⟩
  have A:=one C i blank .skip n .scan 0 rfl
  have B:=scan C i blank n body
  have D:=one C i blank .scan (-1) .done 2 (by rw [left];rfl)
  have time : n+2=(1+n)+1:=by omega
  have eq : run (machine i blank) (openEntry C) (n+2)=frame C i .done 0:=by
    rw [src,time,RecordSource.Printer.run_add]
    change step (machine i blank) (run _ (run _ (frame C i .skip n) (1+n)) 0)=_
    rw [run,RecordSource.Printer.run_add]
    change step (machine i blank) (run _ (step (machine i blank) (frame C i .skip n)) n)=_
    rw [A]
    change step (machine i blank) (run _ (frame C i .scan ((n:ℤ)-1)) n)=_
    rw [show run _ _ n=frame C i .scan (-1) from B,D]
    rfl
  exact ⟨eq,by rw [eq,table];rfl⟩

end Paper7.WordSimulation.MultiTape.RewindWindow
namespace Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
open Guarded

def blank (v : Fin 7→Bool) := decide (alphabet.get v=empty)

theorem physical_blank : Printer.symbol empty=fun _=>false:=by funext i;fin_cases i <;> rfl

theorem live_records (rs : List Interpreter.Row) (ps : List (ℕ×ℕ)) : ∀x∈records rs ps,x.instr≠.plain .halt := by
  intro x h
  rcases List.mem_append.mp h with row|extra
  · obtain ⟨r,_,mem⟩:=List.mem_flatMap.mp row
    simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> simp
  · obtain ⟨r,_,mem⟩:=List.mem_flatMap.mp extra
    simp only [output,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp

theorem file_live (xs : List Fetch) (live : ∀x∈xs,x.instr≠.plain .halt) : empty∉file xs := by
  intro h
  obtain ⟨x,hx,mem⟩:=List.mem_flatMap.mp h
  simp only [record,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at mem
  rcases mem with bad|(h1|lt)
  · contradiction
  · exact (show empty≠.tick by decide) h1.2
  · exact live x hx (Sym.call.inj lt.symm)

theorem op_live (xs : List Fetch) (live : ∀x∈xs,x.instr≠.plain .halt) : (Cmd.plain .halt)∉xs.flatMap instructions := by
  intro h
  obtain ⟨x,hx,mem⟩:=List.mem_flatMap.mp h
  have he:=live x hx
  simp [instructions,visit,Ne.symm he] at mem

theorem detect (s : Sym) : blank (Printer.symbol s)=decide (s=empty) := by
  unfold blank
  rw [show alphabet.get (Printer.symbol s)=s from alphabet.exact s]

theorem rewind_source (C : Config q k 7) (i : Fin k) (xs : List Fetch) (live : ∀x∈xs,x.instr≠.plain .halt)
    (pos : C.head i=(file xs).length) (tape_ : ∀z,C.tape i z=Printer.symbol (Streaming.sym empty (file xs) z)) :
    let R:=run (RewindWindow.machine i blank) (RewindWindow.openEntry C) ((file xs).length+2)
    R=RewindWindow.frame C i .done 0 ∧ (RewindWindow.machine i blank).table[code (read R)]=none := by
  apply RewindWindow.open_recover C i blank _ pos
  · intro j hj;rw [tape_,detect]
    simp only [Streaming.sym,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.toNat_natCast,List.getElem?_eq_getElem hj,Option.getD_some,decide_eq_false_iff_not]
    exact fun e=>file_live xs live (e ▸ List.getElem_mem hj)
  · rw [tape_,detect];rfl

end Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
#print axioms Paper7.WordSimulation.MultiTape.RewindWindow.open_recover
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.rewind_source
