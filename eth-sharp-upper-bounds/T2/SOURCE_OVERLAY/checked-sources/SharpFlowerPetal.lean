import SharpFlowerIngressDispatch

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream
open Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)

private def nterm : Term 1 := .var 0
private def cap : Term 1 := (nterm.plus nterm).plus (.constant 1)
private def delta : Plan 1 := times nterm (put
  (.and (.read (nterm.up.plus index)) (.not (.read index))))

private theorem delta_shape (r : Row) :
    text_ (2*r.n+1) (memory r.body) (2*r.n+1) delta (fun _ : Fin 1=>r.n) =
      bits (r.C \ r.H) := by
  classical
  let v := fun _ : Fin 1 => r.n
  let m := memory r.body
  have len : r.body.length=2*r.n := by simp [Row.body,bits,Nat.two_mul]
  have left (j : ℕ) (hj : j<r.n) :
      m j=decide ((⟨j,hj⟩ : Fin r.n) ∈ r.H) := by
    have b : j<r.body.length := by omega
    rw [show m=memory r.body from rfl,memory_at r.body ⟨j,b⟩]
    change (bits r.H ++ bits r.C)[j]'b = _
    rw [List.getElem_append_left (by simpa [bits] using hj)]
    simp [bits]
  have right (j : ℕ) (hj : j<r.n) :
      m (r.n+j : ℕ)=decide ((⟨j,hj⟩ : Fin r.n) ∈ r.C) := by
    have b : r.n+j<r.body.length := by omega
    rw [show m=memory r.body from rfl,memory_at r.body ⟨r.n+j,b⟩]
    change (bits r.H ++ bits r.C)[r.n+j]'b = _
    rw [List.getElem_append_right (by simp [bits])]
    simp [bits]
  unfold delta
  rw [repeat_ _ _ _ _ _ _ (show nterm.eval v≤2*r.n+1 from by change r.n≤2*r.n+1;omega)]
  change (List.range r.n).flatMap _ = _
  let f (j : ℕ) : Bool := if h : j<r.n then decide ((⟨j,h⟩ : Fin r.n) ∈ r.C \ r.H) else false
  have hscan : (List.range r.n).flatMap (fun j=>text_ (2*r.n+1) m (2*r.n+1)
      (put (.and (.read (nterm.up.plus index)) (.not (.read index)))) (extend v j)) =
      (List.range r.n).flatMap (fun j=>[f j]) := by
    apply List.flatMap_congr
    intro j hj
    have small := List.mem_range.mp hj
    rw [one_]
    apply congrArg (fun b : Bool=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [f,dif_pos small,decide_eq_true_eq,Finset.mem_sdiff,Rel.holds,
      Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    rw [show nterm.eval v=r.n from rfl,right j small,left j small]
    have a : j<2*r.n+1 := by omega
    have b : r.n+j<2*r.n+1 := by omega
    simp [a,b]
  rw [hscan,←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [bits]
  · intro i _ hi
    have q : i<r.n := by simpa [bits] using hi
    simp [f,bits,q]

/-- Real physical petal difference, both sources measured from occupied
heart and clause masks. -/
theorem actual_petal : Prints Row.input (fun r=>bits (r.C \ r.H)) := by
  let v := fun r : Row => fun _ : Fin 1=>r.n
  have f : Prints Row.input (fun r : Row=>bits r.H) := fst_ _ _
  have n : Prints Row.input (fun r : Row=>tally r.n) := f.length_.congr (fun r=>by simp [bits])
  have body : Prints Row.input Row.body := joined _ _
  have req := Files.frame Row.input (by decide : 1≤252) v Row.body (fun _=>n) body
  obtain ⟨D,o,g,A,e,clk,out⟩ := physical (by decide : 1≤252) (.empty : Family 1) delta cap cap
  apply req.raw clk
  intro r
  have run_ := out (v r) r.body (show 0<cap.eval (v r) by change 0<r.n+r.n+1;omega)
  apply run_.trans
  simp only [Family.rows,rows]
  simpa only [cap,nterm,Term.plus,Term.eval,Bin.eval,Nat.two_mul] using delta_shape r

#print axioms actual_petal
end ETHSharpOuter.SparseDfs.Flower


