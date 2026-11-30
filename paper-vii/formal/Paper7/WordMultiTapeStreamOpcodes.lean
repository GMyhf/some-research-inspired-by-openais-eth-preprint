import Paper7.WordMultiTapeTerminalRuns
import Paper7.WordMultiTapePhysicalRecords

/-! A fixed three-tape transducer compiles address records in one
forward source pass. The temporary unary head tracks the emitted right
moves and returns to the origin while printing the matching left moves.
A separate terminal record is recognized in the header state. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
open Interpreter Guarded

inductive Mode where | head | forward | back | done

def num : Mode→Fin 4 | .head=>0 | .forward=>1 | .back=>2 | .done=>3
def dec (i : Fin 4) : Mode:=match i.val with | 0=>.head | 1=>.forward | 2=>.back | _=>.done
def modes : Streaming.Alphabet Mode 2 where
  put x:=bits (BitVec.ofFin (num x) : BitVec 2)
  get v:=dec (bitWord v).toFin
  exact x:=by rw [bitWord_bits,BitVec.toFin_ofFin];cases x <;> rfl

def alphabet : Streaming.Alphabet Sym 7 where
  put:=Printer.symbol
  get v:=Printer.unpack (bitWord v).toFin
  exact x:=by rw [Printer.symbol,bitWord_bits,BitVec.toFin_ofFin,Printer.unpack_index]

def empty : Sym:=.call (.plain .halt)
def opGlyph (x : Cmd) := Printer.symbol (.call x)
def origin (z : ℤ) : Sym := if z=0 then .begin else empty

structure Order where
  next : Mode
  src : Fin 3
  ctr : Fin 3
  emit : Option Cmd

def command : Mode→Sym→Sym→Order
  | .head,.begin,_=>⟨.forward,2,1,none⟩
  | .head,_,_=>⟨.done,1,1,some (.plain .halt)⟩
  | .forward,.tick,_=>⟨.forward,2,2,some (.plain .right)⟩
  | .forward,.call c,_=>⟨.back,2,1,some c⟩
  | .forward,.begin,_=>⟨.done,1,1,some (.plain .halt)⟩
  | .back,_,.begin=>⟨.head,1,1,none⟩
  | .back,_,_=>⟨.back,1,0,some (.plain .left)⟩
  | .done,_,_=>⟨.done,1,1,none⟩

def driver : Cursors.Driver Mode Sym Cmd 2 2 7 :=
  ⟨modes,alphabet,opGlyph,.plain .halt,fun ph v=>let r:=command ph (v 0) (v 1);⟨r.next,![r.src,r.ctr],r.emit⟩⟩

def inputs (f : ℤ→Sym) : Fin 2→ℤ→Sym := ![f,origin]
def state (m : Mode) (p k : ℤ) (ls : List Cmd) : Cursors.State Mode Cmd 2 := ⟨m,![p,k],ls⟩
abbrev Runs (f : ℤ→Sym) := Cursors.Runs driver (inputs f)

theorem one (f : ℤ→Sym) (m : Mode) (p k : ℤ) (ls : List Cmd) (r : Order) (h : command m (f p) (origin k)=r) :
    Runs f (state m p k ls) 1 (state r.next (p+displacement r.src) (k+displacement r.ctr) (ls++r.emit.toList)) := by
  have go:=Cursors.single driver (inputs f) (state m p k ls)
  have eq : driver.transition m (fun i=>inputs f i ((state m p k ls).heads i))=⟨r.next,![r.src,r.ctr],r.emit⟩:=by
    change (let a:=command m (f p) (origin k);(⟨a.next,![a.src,a.ctr],a.emit⟩:Cursors.Rule Mode Cmd 2))=_
    rw [h]
  rw [show (state m p k ls).mode=m from rfl,eq] at go
  apply go.trans
  apply congrArg (Cursors.frame driver (inputs f))
  apply Cursors.State.mk.injEq .. |>.mpr
  exact ⟨rfl,funext (fun i=>by fin_cases i <;> rfl),rfl⟩

theorem forward (f : ℤ→Sym) (p k : ℤ) (n : ℕ) (ls : List Cmd) (data : ∀j : Fin n,f (p+j.val)=.tick) :
    Runs f (state .forward p k ls) n (state .forward (p+n) (k+n) (ls++List.replicate n (.plain .right))) := by
  induction n generalizing p k ls with
  | zero=>simp [Runs,Cursors.Runs,run]
  | succ n ih=>
    have first : f p=.tick:=by simpa using data 0
    have rest (j : Fin n) : f ((p+1)+j.val)=.tick:=by
      have e : p+1+j.val=p+(j.succ.val:ℤ):=by change p+1+(j.val:ℤ)=p+((j.val+1:ℕ):ℤ);push_cast;omega
      rw [e];exact data j.succ
    have eq : command .forward (f p) (origin k)=⟨.forward,2,2,some (.plain .right)⟩:=by rw [first];rfl
    have A : Runs f (state .forward p k ls) 1 (state .forward (p+1) (k+1) (ls++[.plain .right])):=by
      simpa [displacement] using one f _ _ _ _ _ eq
    have B:=ih (p+1) (k+1) (ls++[.plain .right]) rest
    have res:=A.chain driver B
    have p' : p+1+n=p+((n+1:ℕ):ℤ):=by omega
    have k' : k+1+n=k+((n+1:ℕ):ℤ):=by omega
    simpa only [Nat.one_add,p',k',Nat.cast_add,Nat.cast_one,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ] using res

theorem backward (f : ℤ→Sym) (p : ℤ) (n : ℕ) (ls : List Cmd) :
    Runs f (state .back p n ls) n (state .back p 0 (ls++List.replicate n (.plain .left))) := by
  induction n generalizing ls with
  | zero=>simp [Runs,Cursors.Runs,run]
  | succ n ih=>
    have nonzero : (n:ℤ)+1≠0:=by omega
    have eq : command .back (f p) (origin (n+1))=⟨.back,1,0,some (.plain .left)⟩:=by simp [origin,nonzero,empty,command]
    have A : Runs f (state .back p (n+1) ls) 1 (state .back p n (ls++[.plain .left])):=by
      simpa [displacement] using one f _ _ _ _ _ eq
    have res:=A.chain driver (ih (ls++[.plain .left]))
    simpa only [Nat.one_add,Nat.cast_add,Nat.cast_one,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ] using res

end Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.forward
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.backward
