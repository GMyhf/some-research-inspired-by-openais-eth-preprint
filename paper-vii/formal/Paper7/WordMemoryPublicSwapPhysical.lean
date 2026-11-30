import Paper7.WordMemoryPublicSwapTemplate
import Paper7.WordMultiTapeUniformFamily

/-! A single ordinary fixed machine actually writes and runs all gate
records of the comparator plus both payload outputs, for any input width.
Every destination cell is an original numbered CNF gate variable. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open MultiTape MultiTape.Flat MultiTape.Interpreter GateClauses
open MultiTape.CounterCode.Stmt.Emitter

theorem swap_size {I : Type} (l r : Fin w → I):(swap l r).gates=count w+6*w:=by
  simp only [swap,Block.gates_thread,Block.gates_project,Block.gates,Block.gates_muxVector,original_count]
  omega

theorem thread_out {I P O : Type} (c : Block I P) (d : Block (I ⊕ P) O) (p : I → Sig) (b : ℕ) (j : O):
    (lower (c.thread d) p b).out j=
      (lower d (Sum.elim p (lower c p b).out) (b+c.gates)).out j:=by
  simp [Block.thread,Block.retain,Block.gates,lower]

theorem payload {I : Type} (l r : Fin w → I) (pin_ : I → Sig) (b : ℕ) (side : Bool) (j : Fin w):
    (lower (swap l r) pin_ b).out (side,j)=⟨b+count w+(if side then 3*w else 0)+3*j.val+2,false⟩:=by
  let C:=Extra.compare l r;let q:=Sum.elim pin_ (lower C pin_ b).out
  rw [swap,thread_out,project_out]
  cases side with
  | false=>
    change (lower (Block.muxVector (.inr ()) (Sum.inl ∘ l) (Sum.inl ∘ r)) q (b+C.gates)).out j=_
    rw [(mux_vector ..).2 j,original_count];simp
  | true=>
    let low:=Block.muxVector (.inr ()) (Sum.inl ∘ l) (Sum.inl ∘ r)
    change (lower (Block.muxVector (.inr ()) (Sum.inl ∘ r) (Sum.inl ∘ l)) q (b+C.gates+low.gates)).out j=_
    rw [(mux_vector ..).2 j,original_count,show low.gates=3*w from Block.gates_muxVector ..];rfl

def io (w : ℕ) (z : Bool×Fin w):Sig:=⟨(if z.1 then w else 0)+z.2.val,false⟩
def originalSwap (w : ℕ):Block (Bool×Fin w) (Bool×Fin w):=swap (Prod.mk false) (Prod.mk true)
def kernel:Family 1:=let w:Term 1:=.var 0;exchange w (.constant 0) w (w.plus w) false false

theorem from_width (w : ℕ):(kernel.rows (fun _=>w))=(lower (originalSwap w) (io w) (w+w)).body:=
  original_rows _ _ _ _ _ _ _ _ _ _ (fun i=>by simp [io,Term.eval]) (fun i=>by simp [io,Term.eval])

def Whole (F : Family 1) : Prop:=
    ∃C d : ℕ,∀(w : ℕ) (m : ℤ → Bool),∃t,t ≤ C*(w+1)^d ∧ 
      let S:=run F.machine (F.boot (fun _=>w) m) t
      let out:=S.tape ((RecordSource.Physical.Producer.rear (1+F.recordPrinter.scratch)).slot 3)
      (∀a:Aux (originalSwap w),out (w+w+(numbered _ a).val:ℕ) 0=
        gateValues (originalSwap w) (fun i=>sample m (io w i)) a) ∧ 
      (∀side (j:Fin w),out (w+w+count w+(if side then 3*w else 0)+3*j.val+2:ℕ) 0=
        (originalSwap w).run (fun i=>sample m (io w i)) (side,j)) ∧ 
      F.machine.table.get (code (read S))=none

theorem realized (F : Family 1) (real : ∀w,F.rows (fun _=>w)=(lower (originalSwap w) (io w) (w+w)).body):Whole F:=by
  obtain ⟨C,d,physical_⟩:=F.physical
  refine ⟨C,d,?_⟩;intro w m
  obtain ⟨t,ht,mem,stop⟩:=physical_ (fun _=>w) w (fun _=>le_rfl) m
  rw [real] at mem
  have fit (z:Bool×Fin w):(io w z).cell<w+w:=by
    obtain ⟨s,j⟩:=z;have h:=j.isLt;cases s <;>simp [io];omega
  refine ⟨t,ht,fun a=>(mem _).trans (auxiliary _ _ _ fit m a),?_,stop⟩
  intro side j
  have h:=congrFun ((correct (originalSwap w) (io w) (w+w) fit).value m) (side,j)
  change sample _ ((lower (swap (Prod.mk false) (Prod.mk true)) (io w) (w+w)).out (side,j))=_ at h
  rw [payload] at h
  simpa only [sample,Bool.xor_false] using (mem _).trans (by simpa only [sample,Bool.xor_false] using h)

theorem physical:Whole kernel:=realized kernel from_width

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.physical
