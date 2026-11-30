import Paper7.CircuitLanguageDecisionOutput
import Paper7.CircuitLanguageDecoderValidity
import Paper7.CircuitLanguageScratchMap

/-! Fold physical singleton answer records using one fixed ordinary
scan. A missing or false bit is never inferred from a time allowance.
The empty list returns true. -/
namespace Paper7.CircuitLanguages.Preparation.Batch
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def encoded (ys : List Bool) := Scratch.Map.media (fun b=>[b]) ys
def errors (ys : List Bool) := ys.count false
def code : Code 1 4 := ⟨0,3,fun p s=>
  if p=0 then if s.present then .move ⟨1,.right,fun _=>.stay,none⟩
    else .move ⟨3,.stay,fun _=>.stay,some (s.zero 0)⟩
  else if p=1 then .move ⟨2,.right,fun _=>if s.value then .stay else .right,none⟩
  else if p=2 then .move ⟨0,.right,fun _=>.stay,none⟩ else .stop⟩
def frame (p : Fin 4) (pos e : ℕ) (out : Word) : State 1 4:=⟨p,pos,fun _=>e,out.reverse⟩

theorem marker (l tail : Word) (e : ℕ) (A : Word→Bool) :
    tick code (Fields.word (l++true::tail)) A (frame 0 l.length e [])=frame 1 (l.length+1) e [] := by
  simp +decide [tick,code,frame,snapshot,Tagged.at_first,edit,Move.int,Move.nat,displacement]

theorem value (l tail : Word) (e : ℕ) (b : Bool) (A : Word→Bool) :
    tick code (Fields.word (l++b::tail)) A (frame 1 l.length e [])=frame 2 (l.length+1) (e+(!b).toNat) [] := by
  cases b <;> simp +decide [tick,code,frame,snapshot,Tagged.at_first,edit,Move.int,Move.nat,displacement]

theorem sep (x : Input) (p e : ℕ) (A : Word→Bool) : tick code x A (frame 2 p e [])=frame 0 (p+1) e [] := by
  simp +decide [tick,code,frame,edit,Move.int,Move.nat,displacement]

theorem one (l tail : Word) (e : ℕ) (b : Bool) (A : Word→Bool) :
    steps code (Fields.word (l++(Scratch.Map.record [b]++tail))) A (frame 0 l.length e []) 3=
      frame 0 (l.length+3) (e+(!b).toNat) [] := by
  let X:=Fields.word (l++true::b::false::tail)
  have start : tick code X A (frame 0 l.length e [])=frame 1 (l.length+1) e []:=marker l _ e A
  have middle:=value (l++[true]) (false::tail) e b A
  simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at middle
  change tick code X A (tick code X A (tick code X A (frame 0 l.length e [])))=_
  rw [start,middle,sep]

theorem traversed (l : Word) (ys : List Bool) (e : ℕ) (A : Word→Bool) :
    steps code (Fields.word (l++encoded ys)) A (frame 0 l.length e []) (3*ys.length)=
      frame 0 (l.length+3*ys.length) (e+errors ys) [] := by
  induction ys generalizing l e with
  | nil=>simp [steps,errors]
  | cons b bs ih=>
    have first:=one l (encoded bs) e b A
    have more:=ih (l++Scratch.Map.record [b]) (e+(!b).toNat)
    change steps code (Fields.word (l++(Scratch.Map.record [b]++encoded bs))) A _ (3*(bs.length+1))=_
    rw [show 3*(bs.length+1)=3+3*bs.length by omega,add_steps,first]
    have length : (Scratch.Map.record [b]).length=3:=rfl
    rw [List.length_append,length,List.append_assoc] at more
    apply more.trans
    congr 1
    · simp;omega
    · cases b <;> simp [errors,Nat.add_assoc,Nat.add_comm 1]

theorem length (ys : List Bool) : (encoded ys).length=3*ys.length := by
  induction ys with
  | nil=>rfl
  | cons b bs ih=>
    change (Scratch.Map.record [b]++encoded bs).length=3*(bs.length+1)
    rw [List.length_append,ih,show (Scratch.Map.record [b]).length=3 from rfl];omega

theorem flag (ys : List Bool) : decide (errors ys=0)=ys.all id := by
  induction ys with
  | nil=>rfl
  | cons b bs ih=>cases b <;> simp [errors] at ih ⊢;exact ih

theorem fold (ys : List Bool) : Decoder.At (warm (.ofCode code)) (port 1) (Fields.word (encoded ys)) (Fields.word [ys.all id]) (3*ys.length+6) := by
  let q:=Fields.word (encoded ys)
  let d:Data 1:=⟨3*ys.length,fun _=>errors ys,[ys.all id]⟩
  have blank : RawWriter.sourceCell q ((3*ys.length:ℕ):ℤ) 1=false:=by
    rw [←length];exact after_cell _
  have done : tick code q (fun _=>false) (frame 0 (3*ys.length) (errors ys) [])=(d.atPC 3) := by
    push_cast at blank
    simp +decide [tick,code,frame,snapshot,d,Data.atPC,edit,Move.int,Move.nat,displacement,emit,blank,flag]
  have result_ : Runs (.ofCode code) q (fun _=>false) Data.empty d (3*ys.length+1) := by
    refine ⟨(3:Fin 4),3*ys.length+1,le_rfl,?_,rfl⟩
    have run_:=traversed [] ys 0 (fun _=>false)
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at run_
    change tick code q _ (steps code q _ (frame 0 0 0 []) (3*ys.length))=_
    rw [show steps code q _ (frame 0 0 0 []) (3*ys.length)=_ from run_];exact done
  obtain ⟨t,le,ok,head,file⟩:=warmed result_
  exact ⟨t,by change t≤3*ys.length+1+1+4 at le;omega,ok,head,file⟩

end Paper7.CircuitLanguages.Preparation.Batch
#print axioms Paper7.CircuitLanguages.Preparation.Batch.fold
