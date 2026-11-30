import SharpFlowerPolaritySem

namespace ETHSharpOuter.SparseDfs.Flower.Polarity
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs.Flower

private theorem mapped_mem {n : ℕ} (C : Finset (Fin (2*n))) (j : Fin (2*n)) :
    swap n j∈corrected C ↔ j∈C := by simp [corrected]

/-- Adjacent-bit swap expressed as the exact paired order on the tape.
Each output bit is one original physical bit, not a semantic oracle. -/
theorem paired_wire (x : UnitsRequest) :
    bits (corrected x.H)=(List.finRange x.vars).flatMap
      (fun i=>[decide (oddLit i∈x.H),decide (evenLit i∈x.H)]) := by
  let F := fun j : Fin (x.vars*2) =>
    decide (Fin.cast (Nat.mul_comm x.vars 2) j∈corrected x.H)
  have order : bits (corrected x.H)=List.ofFn F := by
    apply List.ext_getElem
    · simp [bits,Nat.mul_comm]
    · intro j hj hk
      simp [bits,F]
  rw [order,List.ofFn_mul]
  have point (i : Fin x.vars) (h : Fin 2) :
      F ⟨i.val*2+h.val,by omega⟩ =
        (fun j : Fin 2=> if j.val=0 then decide (oddLit i∈x.H) else decide (evenLit i∈x.H)) h := by
    fin_cases h
    · have eq : Fin.cast (Nat.mul_comm x.vars 2)
          (⟨i.val*2+0,by omega⟩ : Fin (x.vars*2)) = evenLit i := by
        apply Fin.ext
        change i.val*2+0=i.val+i.val
        omega
      unfold F
      rw [eq]
      change decide (evenLit i∈corrected x.H)=decide (oddLit i∈x.H)
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact (swap_odd i) ▸ mapped_mem x.H (oddLit i)
    · have eq : Fin.cast (Nat.mul_comm x.vars 2)
          (⟨i.val*2+1,by omega⟩ : Fin (x.vars*2)) = oddLit i := by
        apply Fin.ext
        change i.val*2+1=i.val+i.val+1
        omega
      unfold F
      rw [eq]
      change decide (oddLit i∈corrected x.H)=decide (evenLit i∈x.H)
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact (swap_even i) ▸ mapped_mem x.H (evenLit i)
  simp only [point]
  rw [List.ofFn_eq_map,List.flatMap_def]
  rfl

private def nterm : Term 1 := .var 0
private def cap : Term 1 := ((Term.var 0).plus (.var 0)).plus (.constant 1)
private def evenIdx : Term 2 := index.plus index
private def oddIdx : Term 2 := evenIdx.plus (.constant 1)
private def pairPlan : Plan 2 :=
  .seq (Paper7.NativePhysicalSlots.Stream.put (.read oddIdx)) (Paper7.NativePhysicalSlots.Stream.put (.read evenIdx))
private def swapPlan : Plan 1 := times nterm pairPlan

private theorem swapValue (x : UnitsRequest) :
    text_ (2*x.vars+1) (memory x.input) (2*x.vars+1) swapPlan (fun _ : Fin 1=>x.vars)
      = bits (corrected x.H) := by
  let v := fun _ : Fin 1=>x.vars
  let s := 2*x.vars+1
  let m := memory x.input
  have point (i : ℕ) (hi:i<x.vars) :
      text_ s m s pairPlan (extend v i)=
        [decide (oddLit (n:=x.vars) ⟨i,hi⟩∈x.H),decide (evenLit (n:=x.vars) ⟨i,hi⟩∈x.H)] := by
    have ev : evenIdx.eval (extend v i)=(evenLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [evenIdx,evenLit,Term.plus,Term.eval,Bin.eval,index_value]
    have od : oddIdx.eval (extend v i)=(oddLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [oddIdx,evenIdx,oddLit,Term.plus,Term.eval,Bin.eval,index_value]
    have read (j : Fin (2*x.vars)) : m j.val=decide (j∈x.H) := by
      rw [show m=memory x.input from rfl,memory_at x.input ⟨j.val,by simp [UnitsRequest.input,bits]⟩]
      simp [UnitsRequest.input,bits]
    have one (p : Term 2) (j : Fin (2*x.vars)) (e : p.eval (extend v i)=j.val) :
        text_ s m s (Paper7.NativePhysicalSlots.Stream.put (.read p)) (extend v i)=[decide (j∈x.H)] := by
      rw [one_]
      simp only [Rel.holds,e,read,show j.val<s from j.isLt.trans (Nat.lt_succ_self _),
        true_and,decide_eq_true_eq]
    rw [pairPlan,text_,one _ _ od,one _ _ ev]
    rfl
  rw [swapPlan,repeat_ _ _ _ _ _ _ (show nterm.eval v≤s from by change x.vars≤2*x.vars+1;omega),
    paired_wire]
  have ranks : (List.finRange x.vars).map Fin.val=List.range x.vars := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  rw [show nterm.eval v=x.vars from rfl,←ranks,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  exact point j.val j.isLt

/-- Actual ordinary polarity adapter at a CP74 literal-mask boundary.
It reorders adjacent slots and leaves the source program's Boolean
assignment semantics unchanged. -/
theorem actual_transcode :
    Prints (fun x : UnitsRequest=>pair (tally x.vars) x.input) (fun x=>bits (corrected x.H)) := by
  let src := fun x : UnitsRequest=>pair (tally x.vars) x.input
  let v := fun x : UnitsRequest=>fun _ : Fin 1=>x.vars
  have f : Prints src (fun x=>tally x.vars) := fst_ _ _
  have g : Prints src UnitsRequest.input := snd_ _ _
  have req := Files.frame src (by decide : 1≤252) v UnitsRequest.input (fun _=>f) g
  obtain ⟨Z,o,p,A,e,clock,run_⟩ := physical (by decide : 1≤252) (.empty : Family 1) swapPlan cap cap
  apply req.raw clock
  intro x
  have h := run_ (v x) x.input (show 0<cap.eval (v x) by change 0<x.vars+x.vars+1;omega)
  apply h.trans
  simp only [Family.rows,rows]
  simpa [v,cap,Term.plus,Term.eval,Bin.eval,Nat.two_mul] using swapValue x

structure FramedRow where
  r : UnitsRequest
  retained : Word

def FramedRow.input (x : FramedRow) : Word := pair (tally x.r.vars) (pair x.r.input x.retained)
def FramedRow.output (x : FramedRow) : Word :=
  pair (tally x.r.vars) (pair (bits (corrected x.r.H)) x.retained)

theorem actual_framed_transcode : Prints FramedRow.input FramedRow.output := by
  let src := FramedRow.input
  have n : Prints src (fun x=>tally x.r.vars) := fst_ _ _
  have data : Prints src (fun x=>pair x.r.input x.retained) := snd_ _ _
  have swapped := (n.both data.first).then_ (actual_transcode.reindex FramedRow.r)
  exact n.both (swapped.both data.second)

#print axioms actual_framed_transcode
#print axioms paired_wire
#print axioms actual_transcode
end ETHSharpOuter.SparseDfs.Flower.Polarity




