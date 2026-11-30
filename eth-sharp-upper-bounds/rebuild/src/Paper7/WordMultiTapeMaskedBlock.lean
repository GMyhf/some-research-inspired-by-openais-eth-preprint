import Paper7.WordMultiTapeGuardedWriter

/-! Compile arbitrary ordered enable/data port pairs of any Boolean block
to a fixed machine which physically writes just the enabled output bits.
Each signed port is materialized and each addressed access is charged. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter
open DNNF.OrdinaryFile.Writer

def pairOrder (P : List (O×O)) : Fin (P.length+P.length)→O :=
  Sum.elim (fun i=>(P.get i).1) (fun i=>(P.get i).2) ∘ finSumFinEquiv.symm

def targets (b n : ℕ) := List.ofFn (fun j : Fin n=>(b+j.val,b+(n+j.val)))

def masked {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (P : List (O×O)) :=
  Guarded.program (materialize c p b (pairOrder P)) (targets (b+c.gates) P.length)

def outputBits (P : List (O×O)) (value : O→Bool) := emit (P.map (fun t=>(value t.1,value t.2))) []

theorem fields_eq (mem : ℤ→Bool) (ids : List (ℕ×ℕ)) :
    Guarded.fields mem 0 ids=emit (ids.map (fun t=>(mem t.1,mem t.2))) [] := by
  induction ids with
  | nil=>rfl
  | cons z zs ih=>simp only [Guarded.fields,zero_add,List.map_cons,emit_cons,ih]

theorem material_reads {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (order : Fin o→O) (m : ℤ→Bool) (j : Fin o) :
    rows 0 m (materialize c p b order) (b+c.gates+j.val:ℕ)=c.run (fun i=>sample m (p i)) (order j) := by
  have C:=correct c p b fit
  rw [materialize,rows_append]
  exact (copy_value ((lower c p b).out ∘ order) _ (fun x=>C.outputs (order x)) _ o le_rfl j j.isLt).trans
    (congrFun (C.value m) (order j))

theorem material_size {I O : Type} {o : ℕ} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (order : Fin o→O) :
    (materialize c p b order).length=c.gates+o ∧ Inside (b+c.gates+o) (materialize c p b order) := by
  let C:=correct c p b fit
  refine ⟨?_,?_⟩
  · simp only [materialize,List.length_append,C.length,prefix_length]
  · intro r hr
    rcases List.mem_append.mp hr with old|copy
    · exact extend_inside (Nat.le_add_right _ _) C.inside _ old
    · obtain ⟨j,_,rfl⟩:=prefix_mem _ _ _ _ copy
      have h:=(C.outputs (order j)).trans_le (Nat.le_add_right (b+c.gates) o)
      exact ⟨h,h,Nat.add_lt_add_left j.isLt _⟩

theorem masked_value {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (P : List (O×O)) (m : ℤ→Bool) :
    let code:=masked c p b P
    let C:=run Guarded.machine (Guarded.config (Guarded.tape code) (fresh m)) code.length
    let out:=outputBits P (c.run (fun i=>sample m (p i)))
    C.head 0=code.length ∧ C.head 1=0 ∧ C.head 2=out.length ∧
      ∀j : Fin out.length,C.tape 2 j.val 0=out.get j := by
  let rs:=materialize c p b (pairOrder P)
  let base:=b+c.gates
  let ids:=targets base P.length
  let val:=c.run (fun i=>sample m (p i))
  let data:=rows 0 m rs
  have hit : (ids.map (fun t=>(data t.1,data t.2)))=P.map (fun t=>(val t.1,val t.2)) := by
    apply List.ext_getElem
    · simp [ids,targets]
    · intro j hj hk
      have jj : j<P.length:=by simpa using hk
      let k : Fin P.length:=⟨j,jj⟩
      simp only [ids,targets,List.getElem_map,List.getElem_ofFn]
      apply Prod.ext
      · simpa only [k,finSumFinEquiv_symm_apply_castAdd,pairOrder,Function.comp_apply,Sum.elim_inl,Fin.coe_castAdd] using
          material_reads c p b fit (pairOrder P) m (Fin.castAdd P.length k)
      · simpa only [k,finSumFinEquiv_symm_apply_natAdd,pairOrder,Function.comp_apply,Sum.elim_inr] using
          material_reads c p b fit (pairOrder P) m (Fin.natAdd P.length k)
  have same : Guarded.fields data 0 ids=outputBits P val := by rw [fields_eq,hit];rfl
  have real:=Guarded.actual rs ids m
  change _∧_∧_∧∀i : Fin (Guarded.fields data 0 ids).length,_=(Guarded.fields data 0 ids).get i at real
  rw [same] at real
  exact real

theorem masked_cost {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (P : List (O×O)) :
    let k:=P.length+P.length
    let A:=b+c.gates+k
    (masked c p b P).length≤(c.gates+k)*(6*A+3)+P.length*(4*A+2) := by
  let base:=b+c.gates
  let k:=P.length+P.length
  let cap:=base+k
  obtain ⟨len,inside⟩:=material_size c p b fit (pairOrder P)
  have T : ∀z∈targets base P.length,z.1≤cap ∧ z.2≤cap := by
    intro z hit
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hit
    have hi:=i.isLt
    change base+i.val≤base+(P.length+P.length) ∧ base+(P.length+i.val)≤base+(P.length+P.length)
    omega
  have cost:=Guarded.price _ _ cap (fun r h=>⟨(inside r h).1.le,(inside r h).2.1.le,(inside r h).2.2.le⟩) T
  simpa only [masked,len,targets,List.length_ofFn] using cost

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.masked_value
#print axioms Paper7.WordSimulation.MultiTape.Flat.masked_cost
