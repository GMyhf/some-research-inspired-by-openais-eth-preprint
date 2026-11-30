import Paper7.WordMemoryPublicMuxEmitter
import Paper7.WordMemoryPublicGateAddresses

/-! One finite row source reconstructs the exact original compare and
both payload multiplexers. All shared gate cells keep their CNF numbers. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open MultiTape MultiTape.Flat MultiTape.Interpreter
open MultiTape.CounterCode.Stmt.Emitter

def count (w : ℕ):=1+(7*w-1)
def countTerm (w : Term k):Term k:=(Term.constant 1).plus (((Term.constant 7).times w).minus (.constant 1))
theorem counted (w : Term k) (v : Fin k → ℕ):(countTerm w).eval v=count (w.eval v):=by
  simp only [countTerm,count,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]

theorem original_count {I : Type} (l r : Fin w → I):(Extra.compare l r).gates=count w:=by
  change (original w).aig.decls.size=_
  rw [(exact_shape w).2.1];by_cases z:w=0 <;>simp [count,z];omega

theorem both_sources {I : Type} (w L R : ℕ) (u v : Bool) (l r : Fin w → I) (p : I → Sig)
    (left_:∀i,p (l i)=⟨L+i.val,u⟩) (right_:∀i,p (r i)=⟨R+i.val,v⟩):
    p ∘ Fin.addCases l r=fun j=>source w L R u v j.val:=by
  funext j;refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simp [source,i.isLt,left_]
  · change p (Fin.addCases l r (Fin.natAdd w i))=_
    rw [Fin.addCases_right,right_];simp [source]

theorem thread_rows {I P O : Type} (c : Block I P) (d : Block (I ⊕ P) O) (p : I → Sig) (b : ℕ):
    (lower (c.thread d) p b).body=(lower c p b).body++
      (lower d (Sum.elim p (lower c p b).out) (b+c.gates)).body:=by
  simp [Block.thread,Block.retain,Block.gates,lower]

def exchange (w L R d : Term k) (un vn : Bool):Family k:=
  let after:=d.plus (countTerm w)
  let cmp:=d.plus (((.constant 7:Term k).times w).minus (.constant 1))
  .seq (comparator w L R d un vn) <|
  .seq (muxes w after cmp L R un vn)
    (muxes w (after.plus ((.constant 3:Term k).times w)) cmp R L vn un)

theorem original_rows {I : Type} (w L R d : Term k) (un vn : Bool) (v : Fin k → ℕ)
    (l r : Fin (w.eval v) → I) (p : I → Sig)
    (left_:∀i,p (l i)=⟨L.eval v+i.val,un⟩) (right_:∀i,p (r i)=⟨R.eval v+i.val,vn⟩):
    (exchange w L R d un vn).rows v=(lower (swap l r) p (d.eval v)).body:=by
  let W:=w.eval v;let b:=d.eval v
  let C:=Extra.compare l r
  let q:=Sum.elim p (lower C p b).out
  let low:=Block.muxVector (.inr ()) (Sum.inl ∘ l) (Sum.inl ∘ r)
  let high:=Block.muxVector (.inr ()) (Sum.inl ∘ r) (Sum.inl ∘ l)
  have ctrl:q (.inr ())=⟨b+(7*W-1),false⟩:=(lowered W l r p b).2
  have qc:(lower C p b).body=table W b (fun j=>source W (L.eval v) (R.eval v) un vn j):=by
    rw [(lowered W l r p b).1,both_sources _ _ _ _ _ _ _ p left_ right_]
  have sizes:C.gates=count W:=original_count l r
  have ls:low.gates=3*W:=Block.gates_muxVector ..
  rw [swap,thread_rows,project_rows]
  change _=(lower C p b).body++((lower low q (b+C.gates)).body++(lower high q (b+C.gates+low.gates)).body)
  rw [qc,sizes,ls,(mux_vector W (.inr ()) (Sum.inl ∘ l) (Sum.inl ∘ r) q _).1,
    (mux_vector W (.inr ()) (Sum.inl ∘ r) (Sum.inl ∘ l) q _).1]
  simp only [exchange,Family.rows,real_table,mux_bank,counted,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,
    ctrl,Function.comp_apply,show ∀i,q (.inl (l i))=⟨L.eval v+i.val,un⟩ from left_,
    show ∀i,q (.inl (r i))=⟨R.eval v+i.val,vn⟩ from right_]
  rfl

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.original_rows
