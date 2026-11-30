import Paper7.CircuitLanguagePaddingPrinter

/-! Exact prefix extraction and suffix zero validation on arbitrary
two-track binary input. A separate cursor register can then physically
rewind to copy the checked prefix. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized Counter CountBank WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def retain (keep : Bool) (w : Word) := if keep then w else []
def readPrefix (i : Fin 13) (keep : Bool) : Code 13 1:=⟨0,0,fun _ sn=>if sn.zero i then .stop
  else .move ⟨0,.right,fun j=>if j=i then .left else .stay,if keep then some sn.value else none⟩⟩
def data (s : Wide) (i : Fin 13) (v pos : ℕ) (o : Word) : Data 13:=⟨pos,(s.set i v).reg,o⟩

theorem read_one (s : Wide) (i : Fin 13) (keep b : Bool) (l tail out : Word) (v : ℕ) (A : Word→Bool) :
    tick (readPrefix i keep) (Fields.word (l++b::tail)) A ((data s i (v+1) l.length out).atPC 0)=
      (data s i v (l.length+1) (out++retain keep [b])).atPC 0 := by
  cases keep <;> simp [readPrefix,data,retain,Counter.tick,snapshot,edit,Move.int,Move.code,displacement,Counter.emit,Data.atPC,Tagged.at_first,Store.set,update]
  all_goals funext j;by_cases eq:j=i <;>simp [eq,Move.nat,update]

theorem prefix_steps (s : Wide) (i : Fin 13) (keep : Bool) (l w tail out : Word) (A : Word→Bool) :
    steps (readPrefix i keep) (Fields.word (l++(w++tail))) A ((data s i w.length l.length out).atPC 0) w.length=
      (data s i 0 (l++w).length (out++retain keep w)).atPC 0 := by
  induction w generalizing l out with
  | nil=>cases keep <;>simp [steps,retain]
  | cons b w ih=>
    have first:=read_one s i keep b l (w++tail) out w.length A
    have rest:=ih (l++[b]) (out++retain keep [b])
    rw [List.length_cons,show w.length+1=1+w.length by omega,add_steps]
    rw [List.cons_append,show 1+w.length=w.length+1 by omega]
    apply (congrArg (fun state=>steps (readPrefix i keep) (Fields.word (l++b::(w++tail))) A state w.length) first).trans
    cases keep <;> simpa only [retain,Bool.false_eq_true,if_false,if_true,List.append_nil,List.length_append,List.length_singleton,
      List.length_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm 1 w.length] using rest

theorem prefix_run (s : Wide) (i : Fin 13) (keep : Bool) (l w tail out : Word) (A : Word→Bool) (count : s.reg i=w.length) :
    Runs (.ofCode (readPrefix i keep)) (Fields.word (l++(w++tail))) A ⟨l.length,s.reg,out⟩
      ⟨(l++w).length,(s.set i 0).reg,out++retain keep w⟩ w.length := by
  have path:=prefix_steps s i keep l w tail out A
  refine ⟨(0:Fin 1),w.length,le_rfl,?_,?_⟩
  · have orig : s.set i w.length=s:=count ▸ set_self s i
    simpa only [data,orig] using path
  · simp [Piece.ofCode,readPrefix,snapshot,Data.atPC,Store.set,update]

def inspect : Code 13 1:=⟨0,0,fun _ sn=>if sn.present then
  .move ⟨0,.right,fun j=>if j=6 ∧ sn.value then .right else .stay,none⟩ else .stop⟩

theorem inspect_one (s : Wide) (l tail out : Word) (v : ℕ) (b : Bool) (A : Word→Bool) :
    tick inspect (Fields.word (l++b::tail)) A ((data s 6 v l.length out).atPC 0)=
      (data s 6 (v+b.toNat) (l.length+1) out).atPC 0 := by
  cases b <;>simp +decide [inspect,data,Counter.tick,snapshot,edit,Move.int,Move.nat,displacement,Counter.emit,Data.atPC,Tagged.at_first,Store.set,update]
  all_goals funext j;by_cases eq:j=6 <;>simp [eq,update]

theorem suffix_steps (s : Wide) (l w out : Word) (v : ℕ) (A : Word→Bool) :
    steps inspect (Fields.word (l++w)) A ((data s 6 v l.length out).atPC 0) w.length=
      (data s 6 (v+w.count true) (l++w).length out).atPC 0 := by
  induction w generalizing l v with
  | nil=>simp [steps]
  | cons b w ih=>
    have first:=inspect_one s l w out v b A
    have rest:=ih (l++[b]) (v+b.toNat)
    rw [List.length_cons,show w.length+1=1+w.length by omega,add_steps]
    apply (congrArg (fun state=>steps inspect (Fields.word (l++b::w)) A state w.length) first).trans
    cases b <;> simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using rest

theorem suffix_run (s : Wide) (l w out : Word) (A : Word→Bool) :
    Runs (.ofCode inspect) (Fields.word (l++w)) A ⟨l.length,s.reg,out⟩
      ⟨(l++w).length,(s.set 6 (s.reg 6+w.count true)).reg,out⟩ w.length := by
  refine ⟨(0:Fin 1),w.length,le_rfl,?_,?_⟩
  · have raw:=suffix_steps s l w out (s.reg 6) A
    simpa only [data,set_self] using raw
  · have blank:=after_cell (Fields.word (l++w))
    change inspect.fetch 0 _=.stop
    simp only [inspect,snapshot,Data.atPC,show RawWriter.sourceCell (Fields.word (l++w)) ((l++w).length:ℤ) 1=false from blank,Bool.false_eq_true,if_false]
end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.prefix_run
#print axioms Paper7.CircuitLanguages.Preparation.Padded.suffix_run
