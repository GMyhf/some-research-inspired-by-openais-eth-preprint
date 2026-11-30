import Paper7.WordMultiTapeRecordSource

/-! A fixed two-tape transducer copies and expands explicit unary-address
records.  Its four control states scan the source field forward, backward,
then forward to the next record. No indirect read or bulk output operation
is part of its finite transition table. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Printer
open Guarded
open DNNF.OrdinaryFile.Writer

inductive Phase where
  | start | forward | backward | skip
  deriving DecidableEq

def flags : Phase→Fin 2→Bool
  | .start=>![false,false] | .forward=>![false,true] | .backward=>![true,false] | .skip=>![true,true]

def phase (a b : Bool) : Phase :=
  if a then if b then .skip else .backward else if b then .forward else .start

theorem phase_flags (p : Phase) : phase (flags p 0) (flags p 1)=p := by cases p <;> rfl

def index : Sym→Fin 128
  | .begin=>32 | .tick=>33 | .call c=>⟨(tag c).val,(tag c).isLt.trans (by decide)⟩

def unpack (i : Fin 128) : Sym :=
  if h : i.val<32 then .call (untag ⟨i.val,h⟩) else if i.val=33 then .tick else .begin

theorem unpack_index (c : Sym) : unpack (index c)=c := by
  cases c with
  | begin=>rfl | tick=>rfl
  | call c=>simp [index,unpack,(tag c).isLt,untag_tag]

def symbol (c : Sym) := bits (BitVec.ofFin (index c) : BitVec 7)

structure Move where
  next : Phase
  dir : Fin 3
  print : Option Cmd

def action : Phase→Sym→Move
  | .start,_=>⟨.forward,2,none⟩
  | .forward,.tick=>⟨.forward,2,some (.plain .right)⟩
  | .forward,.call c=>⟨.backward,0,some c⟩
  | .forward,.begin=>⟨.start,2,none⟩
  | .backward,.tick=>⟨.backward,0,some (.plain .left)⟩
  | .backward,_=>⟨.skip,2,none⟩
  | .skip,.tick=>⟨.skip,2,none⟩
  | .skip,_=>⟨.start,2,none⟩

structure State where
  mode : Phase
  pc : ℤ
  output : List Cmd

def go (s : State) (c : Sym) : State :=
  let r:=action s.mode c
  ⟨r.next,s.pc+displacement r.dir,s.output++r.print.toList⟩

def config (f : ℤ→Sym) (s : State) : Config 2 2 7 :=
  ⟨flags s.mode,![s.pc,(s.output.length:ℤ)],fun j h=>![symbol (f h),symbol (.call (tape s.output h))] j⟩

def atHead (v : Query 2 2 7→Bool) := unpack (bitWord (fun j=>v (.inr (0,j)))).toFin

def command (v : Query 2 2 7→Bool) : Action 2 2 7 :=
  let r:=action (phase (v (.inl 0)) (v (.inl 1))) (atHead v)
  ⟨flags r.next,fun j=>![(fun i=>v (.inr (0,i))),r.print.elim (fun i=>v (.inr (1,i))) (fun c=>symbol (.call c))] j,
    ![r.dir,if r.print.isSome then 2 else 1]⟩

def machine : Machine 2 2 7 := ⟨Vector.ofFn (fun i=>some (command (decodeKey i)))⟩

theorem decoded (f : ℤ→Sym) (s : State) : atHead (read (config f s))=f s.pc := by
  change unpack (bitWord (bits (BitVec.ofFin (index (f s.pc)) : BitVec 7))).toFin=_
  rw [bitWord_bits,BitVec.toFin_ofFin,unpack_index]

theorem tape_snoc (xs : List Cmd) (c : Cmd) (h : ℤ) :
    tape (xs++[c]) h=if h=(xs.length:ℤ) then c else tape xs h := by
  by_cases neg : h<0
  · have ne : h≠(xs.length:ℤ):=by omega
    simp [tape,neg,ne]
  · by_cases equal : h=(xs.length:ℤ)
    · subst h
      simp [tape]
    · have bound : h.toNat≠xs.length:=by omega
      by_cases low : h.toNat<xs.length
      · simp [tape,neg,equal,List.getElem?_append_left low]
      · have too : xs.length+1≤h.toNat:=by omega
        have end_ : (xs++[c]).length≤h.toNat:=by simpa using too
        simp [tape,neg,equal,List.getElem?_eq_none end_,List.getElem?_eq_none (by omega : xs.length≤h.toNat)]

theorem one (f : ℤ→Sym) (s : State) : step machine (config f s)=config f (go s (f s.pc)) := by
  let C:=config f s
  have table : machine.table[code (read C)]=some (command (read C)) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  let R:=action s.mode (f s.pc)
  have dec : atHead (read C)=f s.pc:=decoded f s
  have mode : phase ((read C) (.inl 0)) ((read C) (.inl 1))=s.mode:=phase_flags s.mode
  change applyAction ((machine.table[code (read C)]).getD _) C=_
  rw [table]
  simp only [Option.getD_some,command,mode,dec]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j
    fin_cases j
    · rfl
    · change (s.output.length:ℤ)+displacement (if R.print.isSome then 2 else 1)=((s.output++R.print.toList).length:ℤ)
      cases h : R.print <;> simp [displacement]
  · funext j z i
    fin_cases j
    · change (if z=s.pc then symbol (f s.pc) i else symbol (f z) i)=symbol (f z) i
      by_cases eq : z=s.pc <;> simp [eq]
    · change (if z=(s.output.length:ℤ) then R.print.elim (fun i=>symbol (.call (tape s.output s.output.length)) i) (fun c=>symbol (.call c)) i
          else symbol (.call (tape s.output z)) i)=symbol (.call (tape (s.output++R.print.toList) z)) i
      cases h : R.print with
      | none=>by_cases eq : z=(s.output.length:ℤ) <;> simp [eq]
      | some c=>by_cases eq : z=(s.output.length:ℤ) <;> simp [eq,tape_snoc]

end Paper7.WordSimulation.MultiTape.RecordSource.Printer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Printer.one
