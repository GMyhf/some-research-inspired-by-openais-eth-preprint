import Paper7.WordClassPhysicalLists
import Paper7.NativeDfsPrintedCharge
import Paper7.ReductionPolynomialSize

noncomputable section
namespace Paper7.WordClass.Advice
open NativeDfsControl NativeDfsControl.Files ReductionLanguages
open NormalBarrier.QuotientRecovery Physical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

/-- The advice is one polynomial-length binary file for each input length.
A single clocked ordinary machine sees the complete raw input and advice. -/
def Advised {α:Type} (s out:α→W):Prop:=
  ∃ad:ℕ→W,PolyBound (fun n=>(ad n).length) ∧
    Prints (fun a=>Files.pair (s a) (ad (s a).length)) out

theorem plain {s out:α→W} (m:Prints s out):Advised s out:=
  ⟨fun _=>[],PolyBound.constant 0,(copy _).first.then_ m⟩

theorem post {s f g:α→W} (a:Advised s f) (m:Prints f g):Advised s g:=by
  obtain ⟨ad,small,run⟩:=a
  exact ⟨ad,small,run.then_ m⟩

theorem congr {s f g:α→W} (a:Advised s f) (eq:∀x,f x=g x):Advised s g:=by
  obtain ⟨ad,small,run⟩:=a
  exact ⟨ad,small,run.congr eq⟩

theorem reindex {s f:α→W} (a:Advised s f) (q:β→α):Advised (s∘q) (f∘q):=by
  obtain ⟨ad,small,run⟩:=a
  exact ⟨ad,small,run.reindex q⟩

theorem frames_small (xs:List W) (B:ℕ) (fit:∀x∈xs,x.length≤B):
    (FoldFiles.frames xs).length≤xs.length*(2*B+1):=by
  induction xs with
  | nil=>simp [FoldFiles.frames]
  | cons x xs ih=>
    have h:=fit x (by simp)
    have h':=ih (fun y hy=>fit y (by simp [hy]))
    simp only [FoldFiles.frames,NativeDfsLeaf.Product.pair_size,List.length_cons]
    calc
      2*x.length+(FoldFiles.frames xs).length+1≤2*B+xs.length*(2*B+1)+1:=by omega
      _=(xs.length+1)*(2*B+1):=by ring

/-- Query lengths may depend on the input. Advice for every reachable length
is present, and its entry is selected from the physically framed table. -/
theorem pre {s query out:α→W} (m:Prints s query) (a:Advised query out):Advised s out:=by
  obtain ⟨ad,⟨B,b,bound⟩,evaluate⟩:=a
  obtain ⟨C,e,reachable⟩:=m.size_bound
  let M:=fun n=>C*(n+1)^e
  let table:=fun n=>List.ofFn (fun i:Fin (M n+1)=>ad i.val)
  let master:=fun n=>FoldFiles.frames (table n)
  let root:=fun a=>Files.pair (s a) (master (s a).length)
  have mh:PolyBound M:=⟨C,e,fun _=>le_rfl⟩
  have cap:=((PolyBound.constant B).mul ((mh.add (PolyBound.constant 1)).pow b))
  have small:PolyBound (fun n=>(master n).length):=by
    apply ((mh.add (PolyBound.constant 1)).mul (((PolyBound.constant 2).mul cap).add (PolyBound.constant 1))).dominated
    intro n
    have h:=frames_small (table n) (B*(M n+1)^b) (by
      intro x hx
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
      rw [←hi]
      exact (bound i.val).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)))
    simpa only [master,table,List.length_ofFn] using h
  have raw:Prints root query:=(copy root).first.then_ m
  let index (a:α):Fin (table (s a).length).length:=
    ⟨(query a).length,by have h:=reachable a;simpa only [table,List.length_ofFn,Nat.lt_succ_iff,M] using h⟩
  have entry:=item (xs:=fun a=>table (s a).length) (copy root).second index raw.length_
  have correct:Prints root (fun a=>ad (query a).length):=entry.congr (fun a=>by simp only [table,index,Fin.getElem_fin,List.getElem_ofFn])
  exact ⟨master,small,(raw.both correct).then_ evaluate⟩

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.pre
