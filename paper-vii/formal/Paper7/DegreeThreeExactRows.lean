import Paper7.DegreeThreeExactFile

/-! Uniform construction of the positive rows from signed literals.
All five temporary names per source clause are affine addresses; the only
source-dependent lookups are the three genuine signed occurrences. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary ExactGate
open scoped Classical

def packet {n m:ℕ} (A:Signed n m) (r:Row n m):Word:=
  triple (nameCode (line A r 0)).val (nameCode (line A r 1)).val (nameCode (line A r 2)).val

theorem switch {α:Type} {s:α→Word} (k:α→Fin 4) (read_:N s (fun a=>(k a).val))
    (f:Fin 4→α→Word) (all_:∀j,Computes s (f j)):Computes s (fun a=>f (k a) a):=by
  let step:=Loops.choose (equals read_ (const s 0)) (all_ 0)
    (Loops.choose (equals read_ (const s 1)) (all_ 1) (Loops.choose (equals read_ (const s 2)) (all_ 2) (all_ 3)))
  apply step.congr;intro a;dsimp only;generalize k a=j;fin_cases j <;>norm_num <;>rfl

variable {α:Type} {s:α→Word} {n m:α→ℕ} (A:∀x,Signed (n x) (m x))
def ReadLiteral:Prop:=∀ (j:Fin 3) (b:Bool),N (key s (n:=m))
  (fun u=>(nameCode (n:=n u.1) (m:=m u.1) (arg (A u.1 u.2 j) b)).val)

theorem local_packets (nv:N s n) (read_:ReadLiteral (s:=s) A):
    Computes (key s (n:=fun x=>m x*4)) (fun z=>packet (A z.1) (.inr (finProdFinEquiv.symm z.2))):=by
  let X:=Item (fun x=>m x*4)
  let u:=key s (n:=fun x=>m x*4)
  let c:=fun z:X=>(finProdFinEquiv.symm z.2).1
  let k:=fun z:X=>(finProdFinEquiv.symm z.2).2
  let at_:=fun z:X=>(⟨z.1,c z⟩:Item m)
  have old:=SumDispatch.source s (fun x=>m x*4)
  have pos:=ordinal s (fun x=>m x*4)
  have i:N u (fun z=>(c z).val):=quot pos (const u 4) (fun _=>by decide)
  have j:N u (fun z=>(k z).val):=rem_ pos (const u 4) (fun _=>by decide)
  have file:Computes u (key s∘at_):=old.both i
  have input (a:Fin 3) (b:Bool):N u (fun z=>(nameCode (n:=n z.1) (m:=m z.1) (arg (A z.1 (c z) a) b)).val):=
    file.then_ ((read_ a b).reindex at_)
  have num:N u (fun z:X=>n z.1):=old.then_ (nv.reindex Sigma.fst)
  have head_:=plus (const u 2) (mul num (const u 2))
  have id_ (a:Fin 5):N u (fun z=>(nameCode (n:=n z.1) (gate_ (c z) a)).val):=
    plus head_ (plus (const u a.val) (mul (const u 5) i))
  apply switch k j (fun t z=>packet (A z.1) (.inr (c z,t)))
  intro v;fin_cases v
  · exact triple_ (input 0 true) (id_ 0) (id_ 1)
  · exact triple_ (input 1 true) (id_ 0) (id_ 2)
  · exact triple_ (id_ 1) (id_ 2) (id_ 3)
  · exact triple_ (id_ 0) (input 2 false) (id_ 4)

theorem packets (nv:N s n) (read_:ReadLiteral (s:=s) A):
    Computes (key s (n:=fun a=>clauses (n a) (m a))) (fun z=>pack (fun x=>table (A x)) z.1 z.2):=by
  let pref:=fun x=>1+n x
  let blanks:=fun x=>m x*4
  let f:=fun (a:α) (u:Fin 1⊕Fin (n a))=>packet (A a) (.inl u)
  have unit:Computes (key s (n:=fun _=>1)) (fun z=>f z.1 (.inl z.2)):=(constant _ (triple 1 0 0)).computes
  have var_:Computes (key s (n:=n)) (fun z=>f z.1 (.inr z.2)):=by
    let u:=key s (n:=n)
    let a:=mul (const u 2) (ordinal s n)
    exact triple_ (plus (const u 2) (plus (const u 1) a)) (plus (const u 2) (plus (const u 0) a)) (const u 0)
  have first:=apply_ s (fun _=>1) n f (const s 1) unit var_
  let both:=fun (x:α) (p:Fin (pref x)⊕Fin (blanks x))=>p.elim
    (fun j=>packet (A x) (.inl (finSumFinEquiv.symm j)))
    (fun j=>packet (A x) (.inr (finProdFinEquiv.symm j)))
  apply (apply_ s pref blanks both (plus (const s 1) nv) first (local_packets A nv read_)).congr
  intro z
  have ident:rowCode.symm z.2=Sum.map finSumFinEquiv.symm finProdFinEquiv.symm (finSumFinEquiv.symm z.2):=rfl
  change both z.1 (finSumFinEquiv.symm z.2)=packet (A z.1) (rowCode.symm z.2)
  rw [ident];cases finSumFinEquiv.symm z.2 <;>rfl

theorem compiled (nv:N s n) (nr:N s m) (read_:ReadLiteral (s:=s) A):
    Computes s (fun x=>(table (A x)).raw):=by
  apply print_ (fun x=>table (A x)) (plus (plus (const s 2) (mul nv (const s 2))) (mul nr (const s 5)))
    (plus (plus (const s 1) nv) (mul nr (const s 4))) (fun _=>by unfold vars;omega)
  exact packets A nv read_

end Paper7.DegreeThreeHamiltonian.ExactFile
#print axioms Paper7.DegreeThreeHamiltonian.ExactFile.compiled
