import Paper7.NativeDfsFileChoice
import Paper7.NativeDfsChoicePorts

/-! Source-level if/else over complete bare files. The unselected
ordinary evaluator takes no transition. Each branch can have
arbitrarily different work time and peak work space. -/
namespace Paper7.NativeDfsControl.Choice
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def tapes (D R:Decider):ℕ:=max D.k R.k
def A (D:Decider) (d:Fin D.k) (R:Decider):=Ports.big D d (Nat.le_max_left D.k R.k)
def B (D R:Decider) (r:Fin R.k):=Ports.big R r (Nat.le_max_right D.k R.k)
def cases_ (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):Decider:=
  ⟨_,_,device (A D d R) (B D R r) (0,0),flags false false D.control R.control,Fin.last _⟩
def port (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):Fin (cases_ D d R r).k:=(1:Fin (max D.k R.k+2))

theorem started (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (x:Input):
    (cases_ D d R r).initial x=make false false D.control R.control (fun _=>0) (Ports.media x):=by
  apply config_ext
  · rfl
  · rfl
  · funext i z b;rw [source_cells];rfl

theorem decision (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (x:Input):
    let Z:=cases_ D d R r
    run Z.machine (Z.initial x) 1=make true (Ports.observed x) D.control R.control (fun _=>0) (Ports.media x):=by
  dsimp only;rw [started];change step (device _ _ _) _=_;apply launch

theorem left_ (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (nz:d.val≠0) (x y:Input) (t W:ℕ)
    (takes:Ports.observed x=false) (live:FileCall.Returns D d x y t W):
    FileCall.Returns (cases_ D d R r) (port D d R r) x y (1+t) W:=by
  let Z:=cases_ D d R r;let L:=A D d R;let Q:=B D R r;let I:=Ports.start D.q (tapes D R+2) D.control x
  have selected:run Z.machine (Z.initial x) 1=laneL R.control I:=by rw [decision,takes];rfl
  have follows (u:ℕ):run Z.machine (Z.initial x) (1+u)=laneL R.control (run L I u):=by
    rw [Sequential.run_add,selected];exact left_run L Q _ _ _ _
  obtain ⟨halt,head,file,space⟩:=Ports.mounted D d (Nat.le_max_left D.k R.k) nz x y t W live
  let S:=run Z.machine (Z.initial x) (1+t)
  have eq:S=laneL R.control (run L I t):=follows t
  refine ⟨?_,?_,?_,?_⟩
  · change (device L Q (0,0)).table[code (read S)]=none;rw [eq];exact (left_table L Q (0,0) R.control (run L I t)).trans (Option.map_eq_none_iff.mpr halt)
  · change S.head (port D d R r)=0;rw [eq];exact head
  · intro a b;change S.tape (port D d R r) a b=_;rw [eq];exact file a b
  · intro j hj i
    cases j with
    | zero=>exact ⟨by change -(W:ℤ)≤0;omega,by change 0≤(W:ℤ);omega⟩
    | succ j=>rw [show j+1=1+j by omega,follows];exact space j (by omega) i

theorem right_ (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (nz:r.val≠0) (x y:Input) (t W:ℕ)
    (takes:Ports.observed x=true) (live:FileCall.Returns R r x y t W):
    FileCall.Returns (cases_ D d R r) (port D d R r) x y (1+t) W:=by
  let Z:=cases_ D d R r;let L:=A D d R;let Q:=B D R r;let I:=Ports.start R.q (tapes D R+2) R.control x
  have selected:run Z.machine (Z.initial x) 1=laneR D.control I:=by rw [decision,takes];rfl
  have follows (u:ℕ):run Z.machine (Z.initial x) (1+u)=laneR D.control (run Q I u):=by
    rw [Sequential.run_add,selected];exact right_run L Q _ _ _ _
  obtain ⟨halt,head,file,space⟩:=Ports.mounted R r (Nat.le_max_right D.k R.k) nz x y t W live
  let S:=run Z.machine (Z.initial x) (1+t)
  have eq:S=laneR D.control (run Q I t):=follows t
  refine ⟨?_,?_,?_,?_⟩
  · change (device L Q (0,0)).table[code (read S)]=none;rw [eq];exact (right_table L Q (0,0) D.control (run Q I t)).trans (Option.map_eq_none_iff.mpr halt)
  · change S.head (port D d R r)=0;rw [eq];exact head
  · intro a b;change S.tape (port D d R r) a b=_;rw [eq];exact file a b
  · intro j hj i
    cases j with
    | zero=>exact ⟨by change -(W:ℤ)≤0;omega,by change 0≤(W:ℤ);omega⟩
    | succ j=>rw [show j+1=1+j by omega,follows];exact space j (by omega) i

def program (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):=cases_ (withSource D) (value D d) (withSource R) (value R r)
def output (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):Fin (program D d R r).k:=port (withSource D) (value D d) (withSource R) (value R r)

theorem selected (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k) (x y:Input) (t W:ℕ)
    (correct:if Ports.observed x then FileCall.Returns R r x y t W else FileCall.Returns D d x y t W):
    ∃u≤3*x.1+7+t,FileCall.Returns (program D d R r) (output D d R r) x y u (max (3*x.1+5) W):=by
  cases flag:Ports.observed x with
  | false=>
    rw [flag,if_neg (by decide:false≠true)] at correct
    obtain ⟨s,hs,done_⟩:=Ports.separate D d x y t W correct
    exact ⟨1+s,by omega,left_ _ _ _ _ (Ports.value_positive D d) x y s _ flag done_⟩
  | true=>
    rw [flag,if_pos rfl] at correct
    obtain ⟨s,hs,done_⟩:=Ports.separate R r x y t W correct
    exact ⟨1+s,by omega,right_ _ _ _ _ (Ports.value_positive R r) x y s _ flag done_⟩

theorem observed_bit (b:Bool) (xs:List Bool):Ports.observed (Fields.word (b::xs))=b:=by
  exact (Counter.at_cell (Fields.word (b::xs)) 0 (Nat.zero_lt_succ _)).1

end Paper7.NativeDfsControl.Choice
#print axioms Paper7.NativeDfsControl.Choice.selected
