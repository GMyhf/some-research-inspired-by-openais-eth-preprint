import SharpFlowerRawCollector

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream
open Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages

structure UnitsRequest where
  vars : ℕ
  H : Finset (Fin (2*vars))

def UnitsRequest.input (z : UnitsRequest) : Word := bits z.H

def evenLit {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨i.val+i.val,by have:=i.isLt;omega⟩
def oddLit {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨i.val+i.val+1,by have:=i.isLt;omega⟩

def UnitsRequest.units (x : UnitsRequest) : List (Finset (Fin (2*x.vars))) :=
  (List.finRange x.vars).flatMap (fun i =>
    (if evenLit i ∈ x.H then [{oddLit i}] else []) ++
    (if oddLit i ∈ x.H then [{evenLit i}] else []))

private def nterm : Term 1 := .var 0
private def slots : Term 1 := nterm.plus nterm
private def loopCap : Term 1 := slots.plus (.constant 1)
private def even_ : Term 2 := index.plus index
private def odd_ : Term 2 := even_.plus (.constant 1)
private def recordPlan (p : Term 2) : Plan 2 :=
  .seq (NativePhysicalSlots.Stream.many slots.up true)
    (.seq (literal [false]) (times slots.up (put (.pure_ (.eq index p.up)))))
private def unitPlan : Plan 1 :=
  times nterm (.seq (.guard_ (.read even_) (recordPlan odd_)) (.guard_ (.read odd_) (recordPlan even_)))

private theorem record_correct (x : UnitsRequest) (i : ℕ) (p : Term 2)
    (z : Fin (2*x.vars)) (h : p.eval (extend (fun _ : Fin 1=>x.vars) i)=z.val) :
    text_ (2*x.vars+1) (memory x.input) (2*x.vars+1) (recordPlan p)
        (extend (fun _ : Fin 1=>x.vars) i) = records [{z}] := by
  classical
  let v := extend (fun _ : Fin 1=>x.vars) i
  have sizes : slots.up.eval v=2*x.vars := by simp [slots,nterm,Term.lifted,Term.plus,Term.eval,Bin.eval,Nat.two_mul,v]
  have ok : slots.up.eval v≤2*x.vars+1 := by rw [sizes];omega
  unfold recordPlan
  rw [text_,many_ _ _ _ _ _ _ ok,text_,literal_,repeat_ _ _ _ _ _ _ ok,sizes]
  have ee : ((List.range (2*x.vars)).flatMap (fun j =>
        text_ (2*x.vars+1) (memory x.input) (2*x.vars+1)
          (put (.pure_ (.eq index p.up))) (extend v j))) = bits ({z} : Finset (Fin (2*x.vars))) := by
    have q (j : ℕ) :
        text_ (2*x.vars+1) (memory x.input) (2*x.vars+1)
          (put (.pure_ (.eq index p.up))) (extend v j)=[decide (j=z.val)] := by
      rw [one_]
      simp only [Rel.holds,Public.Test.holds,index_value,Term.lifted,h,v]
    simp only [q,←List.map_eq_flatMap]
    apply List.ext_getElem
    · simp [bits]
    · intro j _ _
      simp [bits,Fin.ext_iff]
  rw [ee]
  change List.replicate (2*x.vars) true ++ (false::bits {z}) =
    Fields.unary (bits ({z} : Finset (Fin (2*x.vars)))).length ++ (bits {z} ++ [])
  simp only [Fields.unary,bits,List.length_ofFn,List.append_nil,List.append_assoc,List.singleton_append]

private theorem units_value (x : UnitsRequest) :
    text_ (2*x.vars+1) (memory x.input) (2*x.vars+1) unitPlan (fun _ : Fin 1=>x.vars) =
       records x.units := by
  classical
  let v := fun _ : Fin 1=>x.vars
  let s := 2*x.vars+1
  let m := memory x.input
  have point (i : ℕ) (hi : i<x.vars) :
      text_ s m s (.seq (.guard_ (.read even_) (recordPlan odd_))
        (.guard_ (.read odd_) (recordPlan even_))) (extend v i) =
      records ((if evenLit ⟨i,hi⟩ ∈ x.H then [{oddLit ⟨i,hi⟩}] else []) ++
        (if oddLit ⟨i,hi⟩ ∈ x.H then [{evenLit ⟨i,hi⟩}] else [])) := by
    have ev : even_.eval (extend v i)=(evenLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [even_,evenLit,Term.plus,Term.eval,Bin.eval,index_value]
    have od : odd_.eval (extend v i)=(oddLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [odd_,even_,oddLit,Term.plus,Term.eval,Bin.eval,index_value]
    have read (j : Fin (2*x.vars)) : m j.val=decide (j∈x.H) := by
      rw [show m=memory x.input from rfl,memory_at x.input ⟨j.val,by simp [UnitsRequest.input,bits]⟩]
      simp [UnitsRequest.input,bits]
    have test (p : Term 2) (j : Fin (2*x.vars)) (h : p.eval (extend v i)=j.val) :
        (Rel.read p).holds (extend v i) m s ↔ j∈x.H := by
      rw [Rel.holds,h,read]
      simp only [decide_eq_true_eq,true_and,show j.val<s from j.isLt.trans (Nat.lt_succ_self _)]
    have recOdd : text_ s m s (recordPlan odd_) (extend v i) = records [{oddLit (n:=x.vars) ⟨i,hi⟩}] :=
      record_correct x i odd_ (oddLit ⟨i,hi⟩) od
    have recEven : text_ s m s (recordPlan even_) (extend v i) = records [{evenLit (n:=x.vars) ⟨i,hi⟩}] :=
      record_correct x i even_ (evenLit ⟨i,hi⟩) ev
    rw [text_,text_,text_,records_append]
    by_cases a : evenLit (n:=x.vars) ⟨i,hi⟩ ∈ x.H <;>
      by_cases b : oddLit (n:=x.vars) ⟨i,hi⟩ ∈ x.H <;>
      simp [a,b,(test _ _ ev), (test _ _ od),
        recOdd,recEven,
        show records ([] : List (Finset (Fin (2*x.vars))))=[] from rfl]
  have streams : records x.units = (List.finRange x.vars).flatMap (fun i =>
      records ((if evenLit i ∈ x.H then [{oddLit i}] else []) ++
         (if oddLit i ∈ x.H then [{evenLit i}] else []))) := by
    unfold UnitsRequest.units
    generalize List.finRange x.vars = l
    induction l with
    | nil=>rfl
    | cons j l ih=>simp only [List.flatMap_cons,records_append,ih]
  rw [unitPlan,repeat_ _ _ _ _ _ _ (show nterm.eval v≤s from by change x.vars≤2*x.vars+1; omega),streams]
  have ranks : (List.finRange x.vars).map Fin.val=List.range x.vars := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  rw [show nterm.eval v=x.vars from rfl,←ranks,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  exact point j.val j.isLt

/-- Actual singleton unit records of every flipped occupied heart literal.
Literal names are adjacent pairs (2i,2i+1); there is no sign test oracle. -/
theorem actual_flipped_units :
    Prints (fun x : UnitsRequest=>pair (tally x.vars) x.input) (fun x=>records x.units) := by
  let s := fun x : UnitsRequest=>pair (tally x.vars) x.input
  let v := fun x : UnitsRequest=>fun _ : Fin 1=>x.vars
  have f : Prints s (fun x=>tally x.vars) := fst_ _ _
  have g : Prints s UnitsRequest.input := snd_ _ _
  have req := Files.frame s (by decide : 1≤252) v UnitsRequest.input (fun _=>f) g
  obtain ⟨D,o,p,A,e,clk,out⟩ := physical (by decide : 1≤252) (.empty : Family 1) unitPlan loopCap loopCap
  apply req.raw clk
  intro x
  have h := out (v x) x.input (show 0<loopCap.eval (v x) by change 0<x.vars+x.vars+1;omega)
  apply h.trans
  simp only [Family.rows,rows]
  simpa [v,loopCap,slots,nterm,Term.plus,Term.eval,Bin.eval,Nat.two_mul] using units_value x

#print axioms actual_flipped_units
end ETHSharpOuter.SparseDfs.Flower


