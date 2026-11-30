import Paper7.WordMultiTapeProgramTape

/-! A fixed real multitape machine executes arbitrary ordered Boolean RAM
records and emits requested bits. Operand and destination visits have an
explicit head-distance cost. Records can overwrite cells. In particular
the result applies to every topologically addressed fan-in-two DAG. -/
namespace Paper7.WordSimulation.MultiTape.Interpreter

structure Row where
  first : ℕ
  second : ℕ
  dst : ℕ
  lut : Fin 16

def line (r : Row) := access r.first .loadA ++ access r.second .loadB ++ access r.dst (.write r.lut)

def price (r : Row) := 2*(r.first+r.second+r.dst)+3

theorem line_length (r : Row) : (line r).length=price r := by simp [line,access_length,price];omega

theorem line_live (r : Row) : ∀p∈line r,p≠.halt := by
  intro p mem
  rcases List.mem_append.mp mem with before|last
  · rcases List.mem_append.mp before with l|r'
    · exact access_live _ _ (by decide : Op.loadA≠.halt) p l
    · exact access_live _ _ (by decide : Op.loadB≠.halt) p r'
  · exact access_live _ _ (by simp) p last

def writeRow (base : ℤ) (mem : ℤ→Bool) (r : Row) :=
  Function.update mem (base+r.dst) (truth r.lut (mem (base+r.first)) (mem (base+r.second)))

theorem line_value (r : Row) (s : State) (on_ : s.stopped=false) :
    eval (line r) s={s with pc:=s.pc+price r,a:=s.mem (s.ptr+r.first),b:=s.mem (s.ptr+r.second),mem:=writeRow s.ptr s.mem r} := by
  simp only [line,eval_append,at_loadA,at_loadB,at_write,on_,writeRow,price]
  congr 1;push_cast;omega

def rows (base : ℤ) (mem : ℤ→Bool) : List Row→ℤ→Bool
  | []=>mem
  | r::rs=>rows base (writeRow base mem r) rs

def lines (rs : List Row) := rs.flatMap line

theorem lines_length (rs : List Row) : (lines rs).length=(rs.map price).sum := by simp [lines,List.length_flatMap,line_length]

theorem lines_live (rs : List Row) : ∀p∈lines rs,p≠.halt := by
  intro p h
  obtain ⟨r,_,hp⟩:=List.mem_flatMap.mp h
  exact line_live r p hp

theorem lines_value (rs : List Row) (s : State) (on_ : s.stopped=false) :
    let e:=eval (lines rs) s
    e.pc=s.pc+(lines rs).length ∧ e.ptr=s.ptr ∧ e.out=s.out ∧ e.stopped=false ∧
      e.mem=rows s.ptr s.mem rs ∧ e.stream=s.stream := by
  induction rs generalizing s with
  | nil=>simpa [lines,eval,rows] using on_
  | cons r rs ih=>
    let z:=eval (line r) s
    have eq:=line_value r s on_
    have alive : z.stopped=false := by simp [z,eq,on_]
    obtain ⟨pc,hp,ho,halt,mem,out⟩:=ih z alive
    change _∧_∧_∧_∧_∧_
    simp only [lines,List.flatMap_cons,eval_append,List.length_append]
    change _ ∧ (eval (lines rs) z).ptr=s.ptr ∧ _
    refine ⟨?_,hp.trans (by simp [z,eq]),ho.trans (by simp [z,eq]),halt,?_,out.trans (by simp [z,eq])⟩
    · change (eval (lines rs) z).pc = s.pc+((line r).length+(lines rs).length:ℕ)
      rw [pc];simp [z,eq,line_length];omega
    · exact mem.trans (by simp [z,eq,rows])

def paste (p : ℤ) (stream : ℤ→Bool) : List Bool→ℤ→Bool
  | []=>stream
  | b::bs=>paste (p+1) (Function.update stream p b) bs

theorem paste_before (p : ℤ) (stream : ℤ→Bool) (bs : List Bool) (j : ℤ) (lt : j<p) : paste p stream bs j=stream j := by
  induction bs generalizing p stream with
  | nil=>rfl
  | cons b bs ih=>rw [paste,ih _ _ (by omega),Function.update_of_ne (by omega)]

theorem paste_at (p : ℤ) (stream : ℤ→Bool) (bs : List Bool) (i : Fin bs.length) :
    paste p stream bs (p+(i.val:ℤ))=bs.get i := by
  induction bs generalizing p stream with
  | nil=>exact Fin.elim0 i
  | cons b bs ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change paste (p+1) (Function.update stream p b) bs (p+0)=b
      rw [add_zero,paste_before _ _ _ _ (by omega),Function.update_self]
    · change paste (p+1) (Function.update stream p b) bs (p+((j.val+1:ℕ):ℤ))=bs.get j
      have eq : p+((j.val+1:ℕ):ℤ)=p+1+(j.val:ℤ) := by push_cast;omega
      rw [eq]
      exact ih _ _ j

def emits (ids : List ℕ) := ids.flatMap (fun j=>access j .emit)

theorem emits_cons (i : ℕ) (ids : List ℕ) : emits (i::ids)=access i .emit++emits ids := rfl

theorem emits_live (ids : List ℕ) : ∀p∈emits ids,p≠.halt := by
  intro p h
  obtain ⟨i,_,mem⟩:=List.mem_flatMap.mp h
  exact access_live i _ (by decide) p mem

theorem emits_value (ids : List ℕ) (s : State) (on_ : s.stopped=false) :
    eval (emits ids) s={s with pc:=s.pc+(emits ids).length,out:=s.out+ids.length,stream:=paste s.out s.stream (ids.map (fun j : ℕ=>s.mem (s.ptr+j)))} := by
  induction ids generalizing s with
  | nil=>simp [emits,eval,paste]
  | cons i ids ih=>
    simp only [emits_cons,eval_append,at_emit _ _ on_,List.length_append,List.length_cons,List.map_cons,paste]
    rw [ih {s with pc:=s.pc+(2*i+1:ℕ),out:=s.out+1,stream:=Function.update s.stream s.out (s.mem (s.ptr+i))} on_]
    simp only [access_length,Nat.cast_add,Nat.cast_one]
    congr 1 <;> omega

def booleanProgram (rs : List Row) (ids : List ℕ) := lines rs++emits ids

theorem gate_work (rs : List Row) (ids : List ℕ) (A : ℕ)
    (ready : ∀r∈rs,r.first≤A ∧ r.second≤A ∧ r.dst≤A) (out : ∀j∈ids,j≤A) :
    (booleanProgram rs ids).length≤rs.length*(6*A+3)+ids.length*(2*A+1) := by
  have gates : (lines rs).length≤rs.length*(6*A+3) := by
    rw [lines_length]
    induction rs with
    | nil=>simp
    | cons r rs ih=>
      obtain ⟨a,b,c⟩:=ready r List.mem_cons_self
      have later:=ih (fun j h=>ready j (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,price]
      rw [Nat.succ_mul rs.length]
      omega
  have writes : (emits ids).length ≤ ids.length*(2*A+1) := by
    induction ids with
    | nil=>simp [emits]
    | cons j ids ih=>
      have bit:=out j List.mem_cons_self
      have later:=ih (fun z h=>out z (List.mem_cons_of_mem _ h))
      change (access j .emit++emits ids).length≤_
      rw [List.length_append,access_length,List.length_cons,Nat.succ_mul ids.length]
      omega
  simpa only [booleanProgram,List.length_append] using Nat.add_le_add gates writes

def fresh (mem : ℤ→Bool) : State := ⟨0,0,0,false,false,false,mem,fun _=>false⟩

theorem evaluate_records (rs : List Row) (ids : List ℕ) (mem : ℤ→Bool) :
    let p:=booleanProgram rs ids
    let tape:=programTape p
    let real:=run machine (embed tape (fresh mem)) p.length
    real.head 0=p.length ∧ real.head 1=0 ∧ real.head 2=ids.length ∧
    (∀z,real.tape 1 z 0=rows 0 mem rs z) ∧
    ∀i : Fin ids.length,real.tape 2 i.val 0=rows 0 mem rs (ids.get i : ℤ) := by
  let p:=booleanProgram rs ids
  let tape:=programTape p
  let s:=fresh mem
  let z:=eval (lines rs) s
  have live : ∀op∈p,op≠.halt := by
    intro op h
    exact (List.mem_append.mp h).elim (lines_live rs op) (emits_live ids op)
  have sim:=segment tape s p rfl live (loaded_start p)
  obtain ⟨pc,ptr,out,on_,data,stream⟩:=lines_value rs s rfl
  change z.pc=(0:ℤ)+(lines rs).length at pc
  change z.ptr=0 at ptr
  change z.out=0 at out
  change z.mem=rows 0 mem rs at data
  dsimp only
  change _∧_∧_∧_∧_
  rw [sim]
  have executed : eval p s=eval (emits ids) z := eval_append _ _ _
  rw [executed,emits_value ids z on_]
  change z.pc+(emits ids).length=(List.length _ : ℤ) ∧ z.ptr=0 ∧ z.out+ids.length=ids.length ∧
    (∀j,z.mem j=rows 0 mem rs j) ∧ ∀i : Fin ids.length,paste z.out z.stream (ids.map (fun j : ℕ=>z.mem (z.ptr+j))) i.val=_
  refine ⟨by rw [pc,booleanProgram,List.length_append];push_cast;omega,ptr,by rw [out,zero_add],fun j=>congrFun data j,?_⟩
  intro i
  rw [out,ptr,data]
  simpa using paste_at 0 z.stream (ids.map fun j : ℕ=>rows 0 mem rs (j:ℤ)) ⟨i.val,by simp [i.isLt]⟩

end Paper7.WordSimulation.MultiTape.Interpreter
#print axioms Paper7.WordSimulation.MultiTape.Interpreter.gate_work
#print axioms Paper7.WordSimulation.MultiTape.Interpreter.evaluate_records
