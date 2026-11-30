import SharpFlowerIngress

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

namespace Ingress
variable {k : ℕ}
theorem tagged_body (k : ℕ) :
    Prints (Ingress.input (k:=k)) (fun x=>x.leaf::x.input) := by
  let src := Ingress.input (k:=k)
  have flags:=actual_terminal_tags k
  have bit : Prints src (fun x=>[x.leaf]) := by
    apply flags.then_
    let f := fun x : Ingress k => x.rows.isEmpty
    let g := fun x : Ingress k => decide ((∅ : Finset (Fin x.n)) ∈ x.rows)
    have head := Paper7.NativeDfsLeaf.MaskFile.takeBit f (fun x=>[g x])
    have tail_ := dropOne f (fun x=>[g x])
    apply (Paper7.NativeDfsLeaf.MaskFile.choose head (constant _ [true]) tail_).congr
    intro x
    cases h : f x <;> simp [leaf,f,g,h]
  exact bit.append (copy src)

def dispatchWord (x : Ingress k) : Word :=
  if h : x.leaf = true then false::x.input
  else true::(x.scanInput h).state (x.scanInput h).limit

/-- Actual empty-formula/empty-clause bypass; only nonterminal row shapes
invoke the full counted candidate scan. The output routes a terminal leaf
record or returns the scan state. Proper-fuel child packets are not claimed. -/
theorem actual_dispatch (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c B b H h : ℕ,
      ∃ T W : Ingress k → ℕ, (∀ x : Ingress k, x.leaf=true → T x≤H*(x.input.length+1)^h ∧ W x=T x) ∧ ∀ x : Ingress k,
        let P := C*(x.input.length+1)^c
        let Q := B*(x.input.length+1)^b
        ∃ t≤P+1+Q+T x, FileCall.Returns Z o (Fields.word x.input) (Fields.word x.dispatchWord)
          t (max P (Q+W x)) := by
  classical
  obtain ⟨D,d,A,a,K,e,fees,radii,scan⟩ := actual_from_rows k
  let liveIn := {x : Ingress k // ¬x.leaf=true}
  let liveOut (x : liveIn) := (x.1.scanInput x.2).state (x.1.scanInput x.2).limit
  have after_ : Prints (fun x : liveIn=>pair (liveOut x) x.1.input) (fun x=>true::liveOut x) :=
    (fst_ _ _).tag true
  obtain ⟨L,l,G,g,live⟩ := callback (copy (fun x : liveIn=>x.1.input)) after_ D d
  obtain ⟨E,d',H,h,empty⟩ := ((copy (Ingress.input (k:=k))).tag false).returns
  let left : Routine := ⟨L,l⟩
  let right : Routine := ⟨E,d'⟩
  have go (x : Ingress k) :
      ∃ t W, (if x.leaf then right else left).takes x.input x.dispatchWord t W ∧
        (x.leaf=true → t≤H*(x.input.length+1)^h ∧ W=t) := by
    by_cases z : x.leaf=true
    · rw [if_pos z]
      obtain ⟨t,ht,ret⟩ := empty x
      exact ⟨t,t,by simpa only [dispatchWord,dif_pos z,right,Routine.takes] using ret,fun _=>⟨ht,rfl⟩⟩
    · rw [if_neg z]
      let q := x.scanInput z
      obtain ⟨t,_,ret⟩ := scan q
      obtain ⟨u,_,done_⟩ := live ⟨x,z⟩ t _ ret
      exact ⟨u,_,by simpa only [dispatchWord,dif_neg z,left,Routine.takes,liveOut,q] using done_,fun h=> (z h).elim⟩
  choose T W visits using go
  obtain ⟨R,B,b,route⟩ := marked left right
  obtain ⟨Z,o,C,c,tag⟩ := forward (tagged_body k) R.device R.out
  refine ⟨Z,o,C,c,B,b,H,h,T,W,fun x=> (visits x).2,?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := route x.leaf x.input x.dispatchWord (T x) (W x) (visits x).1
  obtain ⟨t,ht,done_⟩ := tag x (Fields.word x.dispatchWord) u _ ret
  exact ⟨t,by omega,done_⟩

private def noRows : Ingress 1 :=
  ⟨0,1,1,[],by decide,by decide,by decide,by simp,by simp⟩

private def emptyRow : Ingress 1 :=
  ⟨0,1,1,[∅],by decide,by decide,by decide,by simp,
    by intro C D hc hd _
       simp only [List.mem_singleton] at hc hd
       exact hc.trans hd.symm⟩

/-- The very same physical printer distinguishes the two cases even
when the unique clause has a zero-length literal mask. -/
theorem zero_slot_fixture :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ t u,
      FileCall.Returns D o (Fields.word noRows.input) (Fields.word [true,false]) t t ∧
      FileCall.Returns D o (Fields.word emptyRow.input) (Fields.word [false,true]) u u := by
  obtain ⟨D,o,A,a,clock⟩ := (actual_terminal_tags 1).returns
  obtain ⟨t,_,f⟩ := clock noRows
  obtain ⟨u,_,g⟩ := clock emptyRow
  exact ⟨D,o,t,u,by simpa [noRows] using f,by simpa [emptyRow] using g⟩

end Ingress
#print axioms Ingress.zero_slot_fixture
#print axioms Ingress.actual_dispatch
end ETHSharpOuter.SparseDfs.Flower



