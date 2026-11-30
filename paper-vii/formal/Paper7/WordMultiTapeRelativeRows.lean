import Paper7.WordMultiTapeCanonicalBlock
import Paper7.WordMultiTapeOffsetTemplate

/-! A fixed Boolean block becomes a fixed counter program that prints
all its Boolean rows. Runtime register values locate the input pins and
the scratch arena. The same circuit works for all valid placements. -/
namespace Paper7.WordSimulation.MultiTape.Flat.Relative
open Interpreter CounterCode CounterCode.Stmt Offset

def locate (pin : Fin n→Fin k) (work : Fin k) (i : ℕ) : Address k :=
  if h : i<n then ⟨pin ⟨i,h⟩,0⟩ else ⟨work,i-n⟩

theorem locate_value (pin : Fin n→Fin k) (work : Fin k) (regs : Fin k→ℕ) (i : ℕ) :
    (locate pin work i).value regs=addresses (regs ∘ pin) (regs work) i := by
  by_cases h : i<n <;> simp [locate,Address.value,addresses,h]

def rowOps (P : ℕ→Address k) (r : Row) : List (Operand k) :=
  [⟨P r.first,.plain .loadA⟩,⟨P r.second,.plain .loadB⟩,⟨P r.dst,.plain (.write r.lut)⟩]

theorem row_ops (pin : Fin n→Fin k) (work : Fin k) (regs : Fin k→ℕ) (r : Row) :
    (rowOps (locate pin work) r).map (atRegs regs)=RecordSource.gate (relocate (addresses (regs ∘ pin) (regs work)) r) := by
  simp [rowOps,atRegs,RecordSource.gate,relocate,locate_value]

def references (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work : Fin k) :=
  (body c).flatMap (rowOps (locate pin work))

theorem file_rows (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work : Fin k) (regs : Fin k→ℕ) :
    (references c pin work).map (atRegs regs)=(instantiated c (regs ∘ pin) (regs work)).flatMap RecordSource.gate := by
  simp [references,instantiated,List.map_flatMap,List.flatMap_map,Function.comp_def,row_ops]

theorem all_operands (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work : Fin k)
    (P : Operand k→Prop) (h : ∀i op,i<n+c.gates+o→P ⟨locate pin work i,op⟩) :
    ∀r∈references c pin work,P r := by
  intro r hr
  obtain ⟨row,member,hit⟩:=List.mem_flatMap.mp hr
  obtain ⟨a,b,d⟩:=inside c row member
  simp only [rowOps,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl <;> exact h _ _ (by assumption)

theorem ref_count (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work : Fin k) :
    (references c pin work).length=3*(c.gates+o) := by
  have count (rs : List Row) : (rs.flatMap (rowOps (locate pin work))).length=3*rs.length:=by
    induction rs with
    | nil=>rfl
    | cons r rs ih=>simp [rowOps,Nat.mul_succ] at ih ⊢;omega
  exact (count _).trans (congrArg (3*·) (length c))

def emit (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work d q : Fin k) : Stmt RecordSource.Sym k :=
  Offset.program d q (references c pin work)

theorem emit_rows (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work d q : Fin k)
    (s : Store RecordSource.Sym k) (dq : d≠q) (wd : work≠d) (wq : work≠q)
    (pd : ∀i,pin i≠d) (pq : ∀i,pin i≠q) (zd : s.reg d=0) (zq : s.reg q=0) :
    Does (emit c pin work d q) s (Offset.cost s.reg (references c pin work))
      {s with out:=s.out++RecordSource.file ((instantiated c (s.reg ∘ pin) (s.reg work)).flatMap RecordSource.gate)} := by
  have safe:=all_operands c pin work (fun r=>r.addr.base≠d ∧ r.addr.base≠q) (by
    intro i op _
    by_cases e : i<n <;> simp [locate,e,wd,wq,pd,pq])
  have h:=Offset.program_run s d q (references c pin work) dq zd zq safe
  rw [file_rows] at h
  exact h

theorem fee_bound (c : Block (Fin n) (Fin o)) (pin : Fin n→Fin k) (work : Fin k) (regs : Fin k→ℕ)
    (B : ℕ) (limited : ∀i,regs i≤B) :
    Offset.cost regs (references c pin work)≤3*(c.gates+o)*(10*B+c.gates+o+5)+1 := by
  let cap:=10*B+c.gates+o+5
  have each:=all_operands c pin work (fun r=>Offset.fee regs r≤cap) (by
    intro i op h
    by_cases e : i<n
    · have b:=limited (pin ⟨i,e⟩);simp [Offset.fee,locate,e,cap];omega
    · have b:=limited work;simp [Offset.fee,locate,e,cap];omega)
  have sum_bound (rs : List (Operand k)) (h : ∀r∈rs,Offset.fee regs r≤cap) : (rs.map (Offset.fee regs)).sum≤rs.length*cap:=by
    induction rs with
    | nil=>simp
    | cons r rs ih=>
      have first:=h r List.mem_cons_self
      have rest:=ih (fun x hit=>h x (List.mem_cons_of_mem _ hit))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have sum:=sum_bound _ each
  rw [ref_count] at sum
  exact Nat.add_le_add_right sum 1

end Paper7.WordSimulation.MultiTape.Flat.Relative
#print axioms Paper7.WordSimulation.MultiTape.Flat.Relative.emit_rows
#print axioms Paper7.WordSimulation.MultiTape.Flat.Relative.fee_bound
