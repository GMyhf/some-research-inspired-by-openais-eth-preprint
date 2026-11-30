import Paper7.WordMultiTapeFlatBlock

/-! Lower a signed multioutput Boolean block to physical three-tape
execution, including copies which materialize signed outputs in the chosen
order. Addresses and the distance to each operand are included. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter

def copyRow {o : ℕ} (src : Fin o→Sig) (base : ℕ) (j : Fin o) : Row :=
  binaryRow (base+j.val) (fun x _=>x) (src j) (src j)

theorem copy_value {o : ℕ} (src : Fin o→Sig) (base : ℕ) (fit : ∀j,(src j).cell<base) (m : ℤ→Bool)
    (k : ℕ) (hk : k≤o) :
    ∀j : Fin o,j.val<k → rows 0 m (prefixRows (copyRow src base) k hk) (base+j.val:ℕ)=sample m (src j) := by
  induction k with
  | zero=>simp
  | succ k ih=>
    intro j hj
    let i : Fin o:=⟨k,by omega⟩
    let R:=prefixRows (copyRow src base) k (by omega)
    let old:=rows 0 m R
    have above : Above base R := by
      intro r hr
      obtain ⟨t,_,rfl⟩:=prefix_mem _ _ _ _ hr
      exact Nat.le_add_right _ _
    rw [prefixRows,rows_append]
    change writeRow 0 old (copyRow src base i) (base+j.val:ℕ)=_
    by_cases now : j.val=k
    · have e : j=i := Fin.ext now
      rw [e]
      rw [show base+i.val=(copyRow src base i).dst from rfl,last_write]
      change readRow (binaryRow _ _ _ _) old=_
      rw [read_binary]
      exact signed_unchanged m base R above _ (fit i)
    · rw [other_write _ _ _ (by change base+j.val≠base+k;omega)]
      exact ih (by omega) j (by omega)

def emitted (base o : ℕ) := List.ofFn (fun j : Fin o=>base+j.val)

def materialize {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (base : ℕ) (order : Fin o→O) :=
  let N:=lower c p base
  N.body++prefixRows (copyRow (N.out ∘ order) (base+c.gates)) o le_rfl

def bytecode {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (base : ℕ) (order : Fin o→O) :=
  booleanProgram (materialize c p base order) (emitted (base+c.gates) o)

theorem bound {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (base : ℕ)
    (fit : ∀i,(p i).cell<base) (order : Fin o→O) :
    let A:=base+c.gates+o
    (bytecode c p base order).length≤(c.gates+o)*(6*A+3)+o*(2*A+1) := by
  let N:=lower c p base
  let ids:=emitted (base+c.gates) o
  let rs:=materialize c p base order
  let cap:=base+c.gates+o
  have C:=correct c p base fit
  have inside : Inside cap rs := by
    intro r hr
    rcases List.mem_append.mp hr with l|right
    · exact extend_inside (Nat.le_add_right _ _) C.inside _ l
    · obtain ⟨j,_,rfl⟩:=prefix_mem _ _ _ _ right
      have h:=C.outputs (order j)
      have hi:=j.isLt
      change (N.out (order j)).cell<cap ∧ (N.out (order j)).cell<cap ∧ base+c.gates+j.val<cap
      have v : (N.out (order j)).cell<cap:=h.trans_le (Nat.le_add_right _ _)
      exact ⟨v,v,Nat.add_lt_add_left hi _⟩
  have outs : ∀i∈ids,i≤cap := by
    intro i hi
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hi
    exact (Nat.add_lt_add_left j.isLt _).le
  have work:=gate_work rs ids cap (fun r h=>⟨(inside r h).1.le,(inside r h).2.1.le,(inside r h).2.2.le⟩) outs
  simpa only [rs,ids,cap,materialize,bytecode,emitted,List.length_ofFn,List.length_append,prefix_length,C.length] using work

theorem real_outputs {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (base : ℕ)
    (fit : ∀i,(p i).cell<base) (order : Fin o→O) (m : ℤ→Bool) :
    let code:=bytecode c p base order
    let actual:=run machine (embed (programTape code) (fresh m)) code.length
    actual.head 0=code.length ∧ actual.head 1=0 ∧ actual.head 2=o ∧
    ∀j : Fin o,actual.tape 2 j.val 0=c.run (fun i=>sample m (p i)) (order j) := by
  let N:=lower c p base
  let ids:=emitted (base+c.gates) o
  let rs:=materialize c p base order
  have cnt : ids.length=o:=List.length_ofFn
  obtain ⟨pc,pos,hd,_,bits⟩:=evaluate_records rs ids m
  refine ⟨pc,pos,hd.trans (congrArg (fun z : ℕ=>(z:ℤ)) cnt),?_⟩
  intro j
  let i : Fin ids.length:=⟨j.val,cnt.symm ▸ j.isLt⟩
  have found : ids.get i=base+c.gates+j.val:=by simp [ids,emitted,i]
  have value:=bits i
  rw [found] at value
  have C:=correct c p base fit
  let v:=rows 0 m N.body
  change _=rows 0 m (N.body++_) (base+c.gates+j.val:ℕ) at value
  rw [rows_append] at value
  exact value.trans ((copy_value (N.out ∘ order) _ (fun u=>C.outputs (order u)) v o le_rfl j j.isLt).trans
    (congrFun (C.value m) (order j)))

def external {n : ℕ} (bits : Fin n→Bool) (z : ℤ) : Bool :=
  if h : 0≤z ∧ z.toNat<n then bits ⟨z.toNat,h.2⟩ else false

theorem external_at {n : ℕ} (bits : Fin n→Bool) (j : Fin n) : external bits j.val=bits j := by simp [external,j.isLt]

theorem finite_program {n o : ℕ} (c : Block (Fin n) (Fin o)) (input : Fin n→Bool) :
    let p:=fun j : Fin n=>(⟨j.val,false⟩ : Sig)
    let code:=bytecode c p n id
    let actual:=run machine (embed (programTape code) (fresh (external input))) code.length
    (∀j : Fin o,actual.tape 2 j.val 0=c.run input j) ∧
    code.length≤(c.gates+o)*(6*(n+c.gates+o)+3)+o*(2*(n+c.gates+o)+1) := by
  let p:=fun j : Fin n=>(⟨j.val,false⟩ : Sig)
  have hv:=real_outputs c p n (fun j=>j.isLt) id (external input)
  constructor
  · simpa [p,sample,external_at] using hv.2.2.2
  · exact bound c p n (fun j=>j.isLt) id

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.real_outputs
#print axioms Paper7.WordSimulation.MultiTape.Flat.finite_program
