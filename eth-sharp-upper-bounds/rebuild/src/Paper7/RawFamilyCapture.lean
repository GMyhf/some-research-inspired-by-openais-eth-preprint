import Paper7.RawFamilyAlphabet

/-! Every public dimension is counted from actual file symbols, and
every payload bit is emitted as a charged initialization row. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open Call Interpreter RecordSource
open DNNF.OrdinaryTree.SparseOrder.SourceTape DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource

def capture : Token k→Stmt Sym (k+48+1)
  | .parameter i=>.inc (parent 48 i)
  | .payload b=>Stmt.Placement.rename (localBank k 48) (Raw.capture (.bit b))
  | .end_=>.skip

def prefixValues (v : Fin k→ℕ) (n : ℕ):Fin k→ℕ:=fun i=>if i.val<n then v i else 0
def header (v : Fin k→ℕ):(n : ℕ)→n≤k→List (Token k)
  | 0,_=>[]
  | n+1,hn=>header v n (by omega)++List.replicate (v ⟨n,hn⟩) (.parameter ⟨n,hn⟩)
def file (v : Fin k→ℕ) (xs : List Bool):List (Token k):=
  header v k le_rfl++xs.map Token.payload++[.end_]

theorem zero_update (p : Fin k→ℕ) (i : Fin k):update p i (p i)=p:=by
  funext j;by_cases e:j=i <;>simp [update,e]
theorem twice_update (p : Fin k→ℕ) (i : Fin k) (a b : ℕ):update (update p i a) i b=update p i b:=by
  funext j;by_cases e:j=i <;>simp [update,e]

theorem unary (p : Fin k→ℕ) (s : Store Sym 48) (i : Fin k) (n : ℕ):
    Fold.Pass capture (pack p s) (List.replicate n (.parameter i)) (2*n)
      (pack (update p i (p i+n)) s):=by
  induction n generalizing p with
  | zero=>simpa only [List.replicate_zero,Nat.mul_zero,Nat.add_zero,zero_update] using Fold.Pass.nil (code:=capture) (pack p s)
  | succ n ih=>
    have first_ : Does (capture (.parameter i)) (pack p s) 1 (pack (update p i (p i+1)) s):=by
      have step : Does (.inc (parent 48 i)) (pack p s) 1
          ((pack p s).set (parent 48 i) ((pack p s).reg (parent 48 i)+1)):=Does.inc ..
      rw [at_parent,set_parent] at step
      exact step
    have rest:=ih (update p i (p i+1))
    rw [show update p i (p i+1) i=p i+1 by simp [update],twice_update] at rest
    have eq:p i+1+n=p i+(n+1):=by omega
    rw [eq] at rest
    have all:=Fold.Pass.cons first_ rest
    simpa only [List.replicate_succ,show 1+1+2*n=2*(n+1) from by omega] using all

theorem headers (v : Fin k→ℕ) (s : Store Sym 48) (n : ℕ) (hn : n≤k):
    Fold.Pass capture (pack (fun _=>0) s) (header v n hn) (2*(header v n hn).length)
      (pack (prefixValues v n) s):=by
  induction n with
  | zero=>simpa [header,prefixValues] using Fold.Pass.nil (code:=capture) (pack (fun _ : Fin k=>0) s)
  | succ n ih=>
    let i:Fin k:=⟨n,hn⟩
    have a:=ih (by omega)
    have b:=unary (prefixValues v n) s i (v i)
    have old:(prefixValues v n) i=0:=by simp [prefixValues,i]
    rw [old,Nat.zero_add] at b
    have next:update (prefixValues v n) i (v i)=prefixValues v (n+1):=by
      funext j
      by_cases eq:j=i
      · subst j;simp [update,prefixValues,i]
      · have ne:j.val≠n:=fun h=>eq (Fin.ext h)
        by_cases lt:j.val<n
        · simp [update,prefixValues,eq,lt,show j.val<n+1 from by omega]
        · simp [update,prefixValues,eq,lt,show ¬j.val<n+1 from by omega]
    rw [next] at b
    simpa only [header,List.length_append,List.length_replicate,Nat.mul_add] using a.join b

theorem parameters_fit (v : Fin k→ℕ) (n : ℕ) (hn : n≤k) (i : Fin k) (hi:i.val<n):
    v i≤(header v n hn).length:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases low:i.val<n
    · have old:=ih (by omega) low
      simp only [header,List.length_append,List.length_replicate]
      omega
    · have eq:i=⟨n,hn⟩:=Fin.ext (show i.val=n by omega)
      subst i
      simp only [header,List.length_append,List.length_replicate]
      omega

theorem payload {s t : Store Sym 48} {xs : List Bool} {n : ℕ}
    (h : Fold.Pass Raw.capture s (xs.map Raw.Input.bit) n t) (p : Fin k→ℕ):
    Fold.Pass capture (pack p s) (xs.map Token.payload) n (pack p t):=by
  induction xs generalizing n s with
  | nil=>cases h;exact .nil _
  | cons b bs ih=>
    cases h with
    | cons one rest=>exact .cons (local_run p one) (ih rest)

theorem captured (v : Fin k→ℕ) (xs : List Bool):
    ∃u,∃last : Store Sym (k+48+1),
      u≤2*(header v k le_rfl).length+xs.length*(10*xs.length+18)+2 ∧
      Fold.Pass capture (Fold.Replay.zero Sym (k+48+1)) (file v xs) u last ∧
      last.reg ∘ parent 48=v ∧ last.out=Compare.file (Raw.seeds 0 xs):=by
  have one:=headers v (Fold.Replay.zero Sym 48) k le_rfl
  have endparams:prefixValues v k=v:=by funext i;simp [prefixValues]
  rw [endparams] at one
  have zero:pack (fun _ : Fin k=>0) (Fold.Replay.zero Sym 48)=Fold.Replay.zero Sym (k+48+1):=all_zero k 48 []
  rw [zero] at one
  obtain ⟨u,hu,two⟩:=Raw.capture_all 0 0 xs
  simp only [Raw.file,List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.zero_add] at hu two
  have two_:=payload two v
  let last:=pack v (Raw.running .tree 0 0 (Scan.bank 0 xs.length 0 0 0 0 0 (Compare.file (Raw.seeds 0 xs))))
  have tail : Fold.Pass capture last [.end_] 2 last:=.cons (Does.skip _) (.nil _)
  refine ⟨_,last,by omega,(one.join two_).join tail,?_,rfl⟩
  funext i;exact at_parent ..

theorem input_bounds (v : Fin k→ℕ) (xs : List Bool):
    (∀i,v i≤(file v xs).length) ∧ xs.length≤(file v xs).length ∧ file v xs≠[]:=by
  have size:(file v xs).length=(header v k le_rfl).length+xs.length+1:=by simp [file,Nat.add_assoc]
  refine ⟨?_,by omega,?_⟩
  · intro i;exact (parameters_fit v k le_rfl i i.isLt).trans (by omega)
  · intro bad;have h:=congrArg List.length bad;rw [size,List.length_nil] at h;omega

#print axioms captured
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
