import Paper7.WordClassBooleanRows
import Paper7.WordClassMagnitude

namespace Paper7.WordClass

open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def inputs (n o : ℕ) : List Origin :=
  List.ofFn (fun i : Fin n=>(true,i.val))++List.replicate o (false,0)

theorem inputs_length (n o : ℕ) : (inputs n o).length=n+o := by simp [inputs]

def originalName (n j : ℕ) := if j<n then j+1 else 0

def inputSlots (n o : ℕ) := 1+(n+o+1+1+1)

def adapter (n o : ℕ) (rs : List Row) (out : Fin o→ℕ) : ProgramFile :=
  let loaded:=fromRows (originalName n) (inputSlots n o) [] rs
  ⟨[false],n+o,inputs n o,[],⟨[],[]⟩,
    ⟨loaded.1,List.ofFn (fun i=>latest (originalName n) loaded.2 (out i))⟩,
    [],[],[],[],List.range o⟩

theorem adapter_width (rs : List Row) (out : Fin o→ℕ) : width (adapter n o rs out)=1 := rfl
theorem adapter_regs (rs : List Row) (out : Fin o→ℕ) : registers (adapter n o rs out)=n+o+1 := by
  change (inputs n o).length+1=_
  rw [inputs_length]

theorem initial_origin (x : Fin n→Bool) (o : ℕ) (j : Fin n) :
    originAt x (inputs n o) j.val=x j := by
  have h : j.val<(List.ofFn (fun i : Fin n=>(true,i.val))).length := by simp
  simp [originAt,inputs,List.getElem?_append_left h,origin,j.isLt]

theorem end_origin (x : Fin n→Bool) (o : ℕ) : originAt x (inputs n o) (n+o)=false := by
  have h : (inputs n o).length≤n+o := by rw [inputs_length]
  simp [originAt,List.getElem?_eq_none h,origin]

theorem input_zero (a : Fin n→Bool) : readBank (inputValues n a) 0=false := by
  rw [read_inside _ _ (show 0<1+n by omega)]
  change (Vector.ofFn (Fin.addCases (fun _ : Fin 1=>false) a))[0]=_
  simp only [Vector.getElem_ofFn]
  exact @Fin.addCases_left 1 n (fun _=>Bool) (fun _=>false) a 0

theorem input_bit (a : Fin n→Bool) (j : Fin n) : readBank (inputValues n a) (j.val+1)=a j := by
  rw [read_inside _ _ (show j.val+1<1+n by have h:=j.isLt;omega)]
  change (Vector.ofFn (Fin.addCases (fun _ : Fin 1=>false) a))[j.val+1]=_
  rw [Vector.getElem_ofFn]
  have e : (⟨j.val+1,by have h:=j.isLt;omega⟩:Fin (1+n))=Fin.natAdd 1 j := Fin.ext (Nat.add_comm ..)
  rw [e]
  exact @Fin.addCases_right 1 n (fun _=>Bool) (fun _=>false) a j

theorem controller_adapts (rs : List Row) (out : Fin o→ℕ) (x : Fin n→Bool)
    (a : Fin (n+o+1+1+1)→Bool) (loaded : ∀i : Fin n,a ⟨i.val,by have h:=i.isLt;omega⟩=x i)
    (i : Fin o) :
    let regs:=n+o+1
    let file:=adapter n o rs out
    (runController 1 (regs+1+1) (regs+(1+1+1)) file.execute a)[(⟨i.val,by have h:=i.isLt;omega⟩:Fin (regs+(1+1+1)))]=rows 0 (Flat.external x) rs (out i) := by
  let v:=inputValues (n+o+1+1+1) a
  have supported : Represents (originalName n) [] v (Flat.external x) := by
    intro j
    by_cases h:j<n
    · let k : Fin (n+o+1+1+1):=⟨j,by omega⟩
      change originalName n j<_ ∧ readBank v (originalName n j)=_
      rw [originalName,if_pos h]
      refine ⟨by change j+1<1+(n+o+1+1+1);omega,?_⟩
      exact (input_bit a k).trans ((loaded ⟨j,h⟩).trans (Flat.external_at x ⟨j,h⟩).symm)
    · change originalName n j<_ ∧ readBank v (originalName n j)=_
      rw [originalName,if_neg h]
      exact ⟨by change 0<1+(n+o+1+1+1);omega,(input_zero a).trans (by simp [Flat.external,h])⟩
  have same := (rows_correct 1 (originalName n) rs [] v (Flat.external x) supported) (out i)
  let pair:=fromRows (originalName n) (inputSlots n o) [] rs
  let z:=evaluateRows 1 pair.1 v
  have val : readBank z (latest (originalName n) pair.2 (out i))=rows 0 (Flat.external x) rs (out i) := same.2
  change (Vector.ofFn (fun j : Fin (n+o+1+(1+1+1))=>
      readBank z ((List.ofFn (fun t=>latest (originalName n) pair.2 (out t)))[j.val]?.getD 0)))[i.val]=_
  rw [Vector.getElem_ofFn]
  have inbounds : i.val<(List.ofFn (fun t=>latest (originalName n) pair.2 (out t))).length := by simp
  simpa only [List.getElem?_eq_getElem inbounds,List.getElem_ofFn,Fin.eta,Option.getD_some] using val

end Paper7.WordClass
#print axioms Paper7.WordClass.controller_adapts
