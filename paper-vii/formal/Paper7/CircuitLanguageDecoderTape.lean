import Paper7.CircuitLanguagePhysicalPair
import Paper7.CircuitLanguageShortWitness

/-! Local ordinary transductions on typed pairs. The input may also
be the output tape. A finite run cannot return a longer present word
than the original input length plus its elapsed steps. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder
open Relativized Counter ReductionLanguages WordSimulation.MultiTape

def At (D : Decider) (port : Fin D.k) (x y : Input) (T : ℕ) :=
  ∃t≤T,let C:=run D.machine (D.initial x) t
    D.stopped C ∧ C.head port=0 ∧ ∀z b,C.tape port z b=RawWriter.sourceCell y z b

theorem away (D : Decider) (x : Input) (i : Fin D.k) (z : ℕ) (b : Fin 2) (t : ℕ) (outside : t≤z) :
    (run D.machine (D.initial x) t).tape i (z:ℤ) b=(D.initial x).tape i (z:ℤ) b := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have stepHead:= (reach D.machine (D.initial x) t i).2
    change (run D.machine (D.initial x) t).head i≤0+(t:ℤ) at stepHead
    have ne : (z:ℤ)≠(run D.machine (D.initial x) t).head i:=by omega
    change (if (z:ℤ)=(run D.machine (D.initial x) t).head i then _ else _)=_
    rw [if_neg ne,ih (by omega)]

theorem size {D : Decider} {i : Fin D.k} {x y : Input} {T : ℕ} (printed : At D i x y T) : y.1≤x.1+T := by
  obtain ⟨t,le,_,_,file⟩:=printed
  by_contra! big
  let z:=x.1+T
  have hv:=(at_cell y z big).2
  have old:=away D x i z 1 t (by dsimp [z];omega)
  rw [file,hv,source_cells] at old
  have lower : x.1≤z:=Nat.le_add_right _ _
  have blank : RawWriter.sourceCell x (z:ℤ) 1=false:=by simp [RawWriter.sourceCell,show ¬z<x.1 by omega]
  split at old <;> simp_all

theorem thenAt {D V : Decider} {i : Fin D.k} {j : Fin V.k} {x y z : Input} {P Q : ℕ}
    (a : At D i x y P) (b : At V j y z Q) : At (call D i V) (slot i j) x z (P+1+Q) := by
  obtain ⟨t,lt,ok,head,bytes⟩:=a
  obtain ⟨u,lu,stop,zero,file⟩:=b
  obtain ⟨v,lv,halt,view,_⟩:=postcall D V i x y t u ok head bytes stop
  obtain ⟨h,z'⟩:=view j
  exact ⟨v,by omega,halt,h.trans zero,fun a b=>(congrArg (fun m=>m a b) z').trans (file a b)⟩

theorem packed {D : Decider} {i : Fin D.k} {x y : Input} {T : ℕ} (run_ : At D i x y T) :
    At (PairMedia.pack D i) (PairMedia.port D i) x (Fields.word (Tagged.pairWord (Fields.bits y) (Fields.bits x)))
      (3*x.1+5+1+T+1+PairMedia.fee y.1 x.1) := by
  obtain ⟨t,lt,first,head,file,origHead,orig⟩:=duplicated x
  obtain ⟨s,ls,ok,start,output⟩:=run_
  obtain ⟨u,lu,done,right,left⟩:=postcall duplicate D copyPort x x t s first head
    (fun z b=>congrArg (fun m=>m z b) file) ok
  obtain ⟨rh,rt⟩:=right i
  obtain ⟨lh,lw⟩:=left originalPort (by decide)
  obtain ⟨v,lv,halt,origin,bytes⟩:=PairMedia.collected (withSource D) (value D i) (saved D) (Ne.symm (saved_ne D i)) x y x u done
    (rh.trans start) (rt.trans (funext fun z=>funext (output z))) (lh.trans origHead) (lw.trans orig)
  exact ⟨v,by omega,halt,origin,fun z b=>congrArg (fun m=>m z b) bytes⟩

def project:=warm (.ofCode PairSplit.code)
theorem projected (q y : Word) : At project (Counter.port 1) (Fields.word (Tagged.pairWord q y)) (Fields.word q) (3*q.length+6) := by
  let d : Data 1:=⟨2*q.length+1,fun _=>0,q⟩
  have ends_ : Runs (Piece.ofCode PairSplit.code) (Fields.word (Tagged.pairWord q y)) (fun _=>false) Data.empty d (2*q.length+2) := by
    refine ⟨(2:Fin 4),2*q.length+2,le_rfl,?_,?_⟩
    · exact PairSplit.pair_run q y _
    · rfl
  obtain ⟨t,le,ok,head,bytes⟩:=warmed ends_
  have bound : t≤3*q.length+6:=by change t≤2*q.length+2+q.length+4 at le;omega
  exact ⟨t,bound,ok,head,bytes⟩

end Paper7.CircuitLanguages.Preparation.Decoder
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.size
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.projected
