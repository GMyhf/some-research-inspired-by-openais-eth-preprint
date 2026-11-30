import Paper7.MainUniformSparseQueue
import Paper7.MainUniformSparseChoiceFile

/-! A queue step physically peels one pending record. It prepends two
computed children or transfers the terminal mask into the answer record
stream. The stop bit reads the actual remaining queue length. -/
noncomputable section
namespace Paper7.MainUniform.SparseQueue
open MainSparse SparseCodes SparseBits SparseLogic NativeDfsControl NativeDfsControl.Files Numbers
variable {k n:ℕ}
def header (n M:ℕ):Word:=pair (tally n) (tally M)
def Frame.file (f:Frame n k):Word:=pair (tally f.fuel) (form k f.F.val)
def queue (xs:List (Frame n k)):Word:=Records.serial (xs.map Frame.file)
def masks (xs:List (Bounded n k)):Word:=Records.serial (xs.map (fun f=>form k f.val))
def complete (xs:List (Bounded n k)):Word:=pair (tally xs.length) (masks xs)
def Run.file (M:ℕ) (r:Run n k):Word:=pair (header n M) (pair (tally r.todo.length) (pair (queue r.todo) (complete r.done_)))
theorem queue_cons (f:Frame n k) (fs:List (Frame n k)):queue (f::fs)=pair f.file (queue fs):=Records.cons ..
theorem mask_cons (f:Bounded n k) (fs:List (Bounded n k)):masks (f::fs)=pair (form k f.val) (masks fs):=Records.cons ..

structure Current (k:ℕ) where
  n : ℕ
  M : ℕ
  mp : 0<M
  f : Frame n k
  fs : List (Frame n k)
  done_ : List (Bounded n k)
namespace Current
def r (p:Current k):Run p.n k:=⟨p.f::p.fs,p.done_⟩
def a (p:Current k):=p.f.children p.M p.mp
def input (p:Current k):Word:=p.r.file p.M
def out (p:Current k):Word:=let u:=p.r.next p.M p.mp;u.todo.isEmpty::u.file p.M
def packet (p:Current k):Word:=match p.a with
  | none=>pair [false] []
  | some (l,r)=>pair [true] (pair (form k l.F.val) (form k r.F.val))
theorem hdr:Computes (input (k:=k)) (fun p=>header p.n p.M):=(copy input).computes.first
theorem current:Computes (input (k:=k)) (fun p=>p.f.file):=by
  have peel:Computes input (fun p:Current k=>pair p.f.file (queue p.fs)):=(copy input).computes.second.second.first.congr (fun p=>queue_cons ..)
  exact peel.first
theorem tail_:Computes (input (k:=k)) (fun p=>queue p.fs):=by
  have peel:Computes input (fun p:Current k=>pair p.f.file (queue p.fs)):=(copy input).computes.second.second.first.congr (fun p=>queue_cons ..)
  exact peel.second
theorem tailCount:N (input (k:=k)) (fun p=>p.fs.length):=by
  apply (minus (copy input).computes.second.first (const input 1)).congr;intro p;change tally (p.fs.length+1-1)=_;rw [Nat.add_sub_cancel]
theorem doneFile:Computes (input (k:=k)) (fun p=>complete p.done_):=(copy input).computes.second.second.second
theorem readPacket (kp:0<k):Computes (input (k:=k)) packet:=by
  have req:=decision kp hdr.first hdr.second (fun p:Current k=>p.mp) (fromTape (F:=fun p:Current k=>p.f.F.val) current.second) (fun p=>p.f.F.property)
  apply (Loops.choose (equals current.first (const input 0)) (constant input (pair [false] [])).computes req).congr
  intro p;change (if decide (p.f.fuel=0) then pair [false] [] else report k p.f.F.val p.M)=packet p
  cases h:p.f.fuel with
  | zero=>simp [packet,a,Frame.children,h]
  | succ d=>
    let q:=candidate (index k p.f.F.val p.M)
    by_cases good:violation p.f.F.val p.M q.1 q.2 <;>
      simp [report,SparseCodes.choose,packet,a,Frame.children,h,show candidate (index k p.f.F.val p.M)=q from rfl,good]

theorem step (kp:0<k):Computes (input (k:=k)) out:=by
  let b:=fun p:Current k=>p.a.isSome
  have code:=readPacket kp
  have flag:Computes input (fun p:Current k=>[b p]):=by
    have labelled:Computes input (fun p:Current k=>pair [b p] (p.a.elim [] (fun z=>pair (form k z.1.F.val) (form k z.2.F.val)))):=by
      apply code.congr;intro p;dsimp only [packet,b];cases p.a <;>rfl
    exact labelled.first
  apply PermissionBridgeOrdinary.cases_file input out b flag
  · let X:={p:Current k//b p=false};let u:X→Current k:=Subtype.val
    have chunk:=(current (k:=k)).second.both (doneFile (k:=k)).second
    have records:Computes input (fun p:Current k=>complete (p.f.F::p.done_)):=by
      apply ((plus doneFile.first (const input 1)).both chunk).congr;intro p;rw [complete,mask_cons];rfl
    have body:=hdr.both (tailCount.both (tail_.both records))
    apply (((equals tailCount (const input 0)).append body).reindex u).congr
    intro z;have stop:z.val.a=none:=Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp z.property)
    change decide (z.val.fs.length=0)::(Run.mk z.val.fs (z.val.f.F::z.val.done_)).file z.val.M=_
    simp only [Function.comp_apply,out,r,Run.next,show z.val.f.children z.val.M z.val.mp=none from stop]
    cases z.val.fs <;>rfl
  · let X:={p:Current k//b p=true};let u:X→Current k:=Subtype.val
    let cs (x:X):Frame x.val.n k×Frame x.val.n k:=x.val.a.get x.property
    have children (x:X):x.val.a=some (cs x):=(Option.some_get _).symm
    have delivered:Computes (input∘u) (fun x:X=>pair [true] (pair (form k (cs x).1.F.val) (form k (cs x).2.F.val))):=by
      apply (code.reindex u).congr;intro x;dsimp only [Function.comp_apply,packet,u];rw [children]
    have left:=delivered.second.first;have right:=delivered.second.second
    have numeric: N (input∘u) (fun x:X=>x.val.f.fuel-1):=(minus current.first (const input 1)).reindex u
    have lengths (x:X):(cs x).1.fuel=x.val.f.fuel-1 ∧ (cs x).2.fuel=x.val.f.fuel-1:=by
      have c:=children x;change x.val.f.children x.val.M x.val.mp=some (cs x) at c
      unfold Frame.children at c
      cases ef:x.val.f.fuel with
      | zero=>simp only [ef] at c;contradiction
      | succ d=>simp only [ef] at c;split at c
                next=>have eq_:=Option.some.inj c;exact ⟨congrArg (fun q=>q.1.fuel) eq_.symm,congrArg (fun q=>q.2.fuel) eq_.symm⟩
                next=>contradiction
    have f1:Computes (input∘u) (fun x=>(cs x).1.file):=(numeric.both left).congr (fun x=>by change pair (tally _) _=pair (tally _) _;rw [(lengths x).1])
    have f2:Computes (input∘u) (fun x=>(cs x).2.file):=(numeric.both right).congr (fun x=>by change pair (tally _) _=pair (tally _) _;rw [(lengths x).2])
    have stack:=f1.both (f2.both (tail_.reindex u))
    have all_:=(hdr.reindex u).both (((plus tailCount (const input 2)).reindex u).both (stack.both (doneFile.reindex u)))
    apply ((constant (input∘u) [false]).computes.append all_).congr;intro x
    change false::pair _ (pair (tally (x.val.fs.length+2)) (pair _ _))=_
    simp only [Function.comp_apply,out,r,Run.next,show x.val.f.children x.val.M x.val.mp=some (cs x) from children x,
      Run.file,queue_cons,List.length_cons]
    rfl
end Current
end Paper7.MainUniform.SparseQueue
#print axioms Paper7.MainUniform.SparseQueue.Current.step
