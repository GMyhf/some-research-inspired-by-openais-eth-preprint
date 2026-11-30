import Paper7.DNNFOriginalPublicPortMachine

/-! The single physical machine starts at all-zero heads, on the raw
geometry and finite unary width. It returns the port directory that
agrees with absolute addresses in the unmodified original CNF file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine
open WordSimulation WordSimulation.MultiTape OrdinarySource DefinitionalCNF OrdinaryFile.Writer
open Directory
open PublicTree.Width (unary)

theorem input_heads (a : ℕ) (xs : List Token) (i : Fin 6) : (initial a xs).head i=0:=by fin_cases i <;> rfl

theorem input_fields (a : ℕ) (xs : List Token) (z : ℤ) :
    (initial a xs).tape 0 z=tokenAlpha.put (tokenTape xs z) ∧
    (initial a xs).tape 1 z=widthAlpha.put (unary a z) ∧
    (∀ (i : Fin 6) (_ : (2 : ℕ) ≤ Fin.val i), (initial a xs).tape i z=(fun _=>false)) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  fin_cases i
  · cases hi
  · change 2≤1 at hi;omega
  · change outputs (Streaming.sym .stop [] z)=_
    have no : Streaming.sym Tag.stop [] z=.stop:=by simp [Streaming.sym]
    rw [no];exact blankTag
  · rfl
  · rfl
  · rfl

theorem finite_input (a : ℕ) (ts : List Token) (z : ℤ) :
    (z<0 ∨ (ts.length:ℤ)≤z)→(initial a ts).tape 0 z=(fun _=>false) := by
  intro bound
  rw [(input_fields a ts z).1]
  have none_ : tokenTape ts z=none:=by
    rcases bound with h|h
    · simp [tokenTape,h]
    · have out : ts.length≤z.toNat:=by omega
      simp [tokenTape,List.getElem?_eq_none out]
  rw [none_];funext i;fin_cases i <;> rfl

theorem finite_width (a : ℕ) (ts : List Token) (z : ℤ) :
    (z≤0 ∨ (a:ℤ)+1<z)→(initial a ts).tape 1 z=(fun _=>false) := by
  intro bound
  rw [(input_fields a ts z).2.1]
  have no : unary a z=none:=by
    rcases bound with low|hi
    · simp [unary,low]
    · have p : ¬z≤0:=by omega
      have q : ¬z≤(a:ℤ):=by omega
      have r : z≠(a:ℤ)+1:=by omega
      simp [unary,p,q,r]
  rw [no];funext i;fin_cases i <;> rfl

theorem original (s : Shape V) (F : CNF V) (a : ℕ) :
    let ts:=grammar (erased s) (F.map List.length)
    let src:=cells s F a
    let L:=src.length
    let ps:=Directory.ports 0 src
    let disk:=((ps.map (Prod.map kind id))++[(Tag.stop,L)]).flatMap record
    (∀p : SourcePin a,findPort p L ps=(port src p).cell) ∧
      ∃n,n≤L*(2*a+3)+1+L+(L+1)*(2*L+3)+7 ∧
        let C:=MultiTape.run machine (initial a ts) n
        C.head 5=disk.length ∧ (∀z,C.tape 5 z=markBits (Streaming.sym .seal disk z)) ∧
        machine.table[MultiTape.code (MultiTape.read C)]=none := by
  let ts:=grammar (erased s) (F.map List.length)
  let src:=cells s F a
  let xs:=ts.flatMap (expand a)
  let L:=src.length
  have eq : xs=src.map tag:=actual ..
  have len : xs.length=L:=by rw [eq,List.length_map]
  have live : Tag.stop∉xs:=eq ▸ tags_live src
  have listed:=Directory.original s F a
  have coords : entries 0 xs=(Directory.ports 0 src).map (Prod.map kind id):=listed.1
  have bytes : collection xs=((Directory.ports 0 src).map (Prod.map kind id)++[(Tag.stop,L)]).flatMap record:=by rw [collection,coords,len]
  have timed : scanWork xs≤(L+1)*(2*L+3):=by
    unfold scanWork
    have x:=Directory.cost 0 xs
    simp only [Nat.zero_add,len] at x
    rw [len,Nat.succ_mul L]
    omega
  have first_ : duration a ts≤L*(2*a+3)+1:=time_file s F a
  obtain ⟨n,small,head,produced,halt⟩:=run a ts live
  change n≤duration a ts+xs.length+scanWork xs+7 at small
  rw [len] at small
  refine ⟨listed.2,n,by change n≤L*(2*a+3)+1+L+(L+1)*(2*L+3)+7;omega,?_,?_,halt⟩
  · exact head.trans (congrArg (fun ys=>(ys.length:ℤ)) bytes)
  · intro z
    exact (produced z).trans (congrArg (fun ls=>markBits (Streaming.sym .seal ls z)) bytes)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine.original
