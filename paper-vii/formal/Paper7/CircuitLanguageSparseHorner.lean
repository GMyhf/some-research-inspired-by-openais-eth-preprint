import Paper7.DNNFExplicitCounterBank
import Paper7.CircuitLanguageCounterChoice
import Paper7.CircuitSparseWords
import Paper7.CircuitOracleCounterInput

/-! The prime producer scans the original binary word for its residue
using modular doubling and the actual bit under the head. Inputs are
never converted to exponential-size unary integers. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueScan
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open DNNF.Explicit.CounterBank (Env bank sumProgram sum_run)
def env (p u : ℕ) : Env:=⟨p,u,0,0,0⟩
def store (p u : ℕ) (out : Word):=bank (env p u) 0 0 0 out
def reset : Stmt Bool 12:=(clear 1).seq ((move 5 1).seq (clear 6))
def addBit (b : Bool) : Stmt Bool 12:=(sumProgram [false,false] b).seq reset

theorem reset_ok (p u v : ℕ) (out : Word) : Does reset (bank (env p u) v (p-v) 0 out)
    (2*u+1+(3*v+1+(2*(p-v)+1))) (store p v out) := by
  let s:=bank (env p u) v (p-v) 0 out
  let a:=s.set 1 0
  let b:=(a.set 5 0).set 1 (a.reg 1+a.reg 5)
  have f:=cleared s (1:Fin 12)
  have g:=moved a (5:Fin 12) 1 (by decide)
  have h:=cleared b (6:Fin 12)
  have last_ : b.set 6 0=store p v out := by
    ext i
    · fin_cases i <;>simp [s,a,b,env,bank,store,Store.set,update]
    · rfl
  rw [last_] at h
  exact Does.seq f (Does.seq g h)

theorem update_ok (p u : ℕ) (small : u<p) (b : Bool) (out : Word) :
    ∃t≤80*(p+1)^2,Does (addBit b) (store p u out) t (store p (Sparse.step p u b) out) := by
  let e:=env p u
  let v:=Sparse.step p u b
  obtain ⟨t,bound,path⟩:=sum_run e [false,false] b out small (by change 0<p;omega) (by decide)
  have eq : (DNNF.Explicit.CounterBank.inputSum e [false,false]+b.toNat)%e.modulus=v:=by
    dsimp only [v]
    rw [Sparse.step_mod p u b small]
    simp [e,env,DNNF.Explicit.CounterBank.inputSum,DNNF.Explicit.CounterBank.inputValue,two_mul]
  rw [eq] at path
  have rest:=reset_ok p u v out
  have lt : v<p:=by dsimp [v];rw [Sparse.step_mod p u b small];exact Nat.mod_lt _ (by omega)
  have lower:=Nat.sub_le p v
  change t≤64*(p+1)^2 at bound
  refine ⟨_,?_,Does.seq path rest⟩
  nlinarith only [bound,lt,small,lower]

def forward : Piece 12:=.ofCode (Control.single (fun _=>⟨.right,fun _=>.stay,none⟩))
def part := (Control.choose (fun s : Snap 12=>s.value) (.arith (addBit true)) (.arith (addBit false))).thenDo forward
def program := Control.loopPiece (fun s : Snap 12=>s.present) part
def val (p : ℕ) (w : Word) (u : ℕ) := w.foldl (Sparse.step p) u

theorem fits (p : ℕ) (w : Word) (u : ℕ) (small : u<p) : val p w u<p := by
  induction w generalizing u with
  | nil=>exact small
  | cons b bs ih=>apply ih;rw [Sparse.step_mod p u b small];exact Nat.mod_lt _ (by omega)

theorem original (p n : ℕ) (x : Fin n→Bool) (u : ℕ) : val p (List.ofFn x) u=Sparse.scan p n x u := by
  induction n generalizing u with
  | zero=>simp [val,Sparse.scan]
  | succ n ih=>rw [List.ofFn_succ];exact ih (fun i=>x i.succ) _

def progress (p : ℕ) (x : Input) (out : Word) (i : ℕ) : Data 12:=
  ⟨i,(store p (val p ((Fields.bits x).take i) 0) out).reg,out⟩
def fee (n p : ℕ) := n*(80*(p+1)^2+5)
theorem full (p : ℕ) (pos : 0<p) (x : Input) (out : Word) (A : Word→Bool) :
    Runs program x A ⟨0,(store p 0 out).reg,out⟩
      ⟨x.1,(store p (Sparse.scan p x.1 x.2 0) out).reg,out⟩ (fee x.1 p) := by
  let s:=progress p x out
  let w:=Fields.bits x
  have en (i : ℕ) (live : i<x.1) : Control.guardAt (fun sn : Snap 12=>sn.present) x (s i)=true:=(at_cell x i live).2
  have stop : Control.guardAt (fun sn : Snap 12=>sn.present) x (s x.1)=false:=after_cell x
  have round_ (i : ℕ) (live : i<x.1) : Runs part x A (s i) (s (i+1)) (80*(p+1)^2+3) := by
    let b:=x.2 ⟨i,live⟩
    let u:=val p (w.take i) 0
    let v:=Sparse.step p u b
    have len : i<w.length:=by simpa [w,Fields.bits] using live
    have one : val p (w.take (i+1)) 0=v := by
      simp only [val,List.take_succ_eq_append_getElem len,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [show w[i]=b from List.getElem_ofFn ..];rfl
    have read_ : Control.guardAt (fun sn : Snap 12=>sn.value) x (s i)=b:=(at_cell x i live).1
    obtain ⟨t,le,action⟩:=update_ok p u (fits p _ 0 pos) b out
    let end_ : Data 12:=⟨i,(store p v out).reg,out⟩
    have real : Runs (.arith (addBit b)) x A (s i) end_ (80*(p+1)^2):=run_more (run_arith x A i action) le
    have choose : Runs (Control.choose (fun sn : Snap 12=>sn.value) (.arith (addBit true)) (.arith (addBit false))) x A (s i) end_ (1+80*(p+1)^2) := by
      cases h:b with
      | false=>exact Control.chosen_no _ _ _ _ _ _ _ (read_.trans h) (h ▸ real)
      | true=>exact Control.chosen_yes _ _ _ _ _ _ _ (read_.trans h) (h ▸ real)
    have fwd:=Control.actual (fun _ : Snap 12=>⟨.right,fun _=>.stay,none⟩) x A end_
    have dest : Control.effect ⟨.right,fun _=>.stay,none⟩ end_=s (i+1):=by
      simp only [s,progress,one,show (Fields.bits x).take (i+1)=w.take (i+1) from rfl,Control.effect,end_,Move.int,Move.code,
        WordSimulation.MultiTape.displacement,Nat.cast_add,Nat.cast_one,Move.nat,Option.toList_none,List.append_nil]
      rfl
    change Runs forward x A end_ (Control.effect _ end_) 1 at fwd
    rw [dest] at fwd
    exact run_more (run_join choose fwd) (by omega)
  have all_:=Control.rounds _ part x A x.1 (80*(p+1)^2+3) s en stop round_
  have n : (Fields.bits x).length=x.1:=List.length_ofFn
  simpa only [s,progress,List.take_zero,val,List.foldl_nil,Nat.cast_zero,List.take_of_length_le n.le,
    show (Fields.bits x).foldl (Sparse.step p) 0=Sparse.scan p x.1 x.2 0 from original ..,fee,Nat.add_assoc] using all_
end Paper7.CircuitLanguages.Preparation.ResidueScan
#print axioms Paper7.CircuitLanguages.Preparation.ResidueScan.full
