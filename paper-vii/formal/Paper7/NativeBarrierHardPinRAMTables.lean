import Paper7.NativeBarrierHardPinTables

/-! The emitted streams contain the actual truth rows. Reading a table
compares its stored bit patterns and does not recompute its clause or copy rule. -/
namespace Paper7.NativeHardPins.Tables
structure Stored (E:Type) where
  ports:List E
  cells:List (List Bool×Bool)

def emit (r:Record E):Stored E:=⟨r.ports,r.rows⟩

def compareBits:List Bool→List Bool→Bool×ℕ
  | [],[] =>(true,2)
  | [],_::_|_::_,[] =>(false,2)
  | a::as,b::bs=>if a=b then let q:=compareBits as bs;(q.1,q.2+4) else (false,4)

theorem compared (as bs:List Bool):(compareBits as bs).1=decide (as=bs) ∧ (compareBits as bs).2≤4*as.length+2:=by
  induction as generalizing bs with
  | nil=>cases bs <;>simp [compareBits]
  | cons a as ih=>cases bs with
    | nil=>simp [compareBits]
    | cons b bs=>
      by_cases h:a=b
      · have z:=ih bs;subst b;simp [compareBits,z.1];omega
      · simp [compareBits,h];omega

def readRows (bs:List Bool):List (List Bool×Bool)→Bool×ℕ
  | []=>(false,1)
  | r::rs=>
    let hit:=compareBits bs r.1
    if hit.1 && r.2 then (true,hit.2+4) else
      let u:=readRows bs rs;(u.1,hit.2+4+u.2)
theorem rows_read (bs:List Bool) (rs:List (List Bool×Bool)):
    (readRows bs rs).1=rs.any (fun r=>(r.1==bs)&&r.2) ∧ (readRows bs rs).2≤(4*bs.length+6)*rs.length+1:=by
  induction rs with
  | nil=>simp [readRows]
  | cons r rs ih=>
    have cmp:=compared bs r.1
    have bit:(compareBits bs r.1).1=(r.1==bs):=by rw [cmp.1];apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,beq_iff_eq];exact eq_comm
    rw [readRows,List.any_cons,List.length_cons,Nat.mul_succ]
    by_cases hit:(compareBits bs r.1).1 && r.2
    · rw [if_pos hit,←bit,hit];simp;omega
    · rw [if_neg hit,←bit,Bool.eq_false_iff.mpr hit];simp [ih.1];omega

def readTable (q:Stored E) (s:E→Bool):Bool×ℕ:=
  let rr:=readRows (q.ports.map s) q.cells;(rr.1,5*q.ports.length+5+rr.2)
theorem read_emit (r:Record E) (s:E→Bool):(readTable (emit r) s).1=r.lookup s:=(rows_read _ _).1

theorem read_short (r:Record E) (s:E→Bool) (short:r.ports.length≤3):(readTable (emit r) s).2≤165:=by
  have h:=(rows_read (r.ports.map s) r.rows).2
  have rows_:r.rows.length≤2^3:=by rw [Record.rows,List.length_map,rows_count];exact Nat.pow_le_pow_right (by decide) short
  simp only [List.length_map] at h;have hh:r.rows.length≤8:=rows_
  have b:(4*r.ports.length+6)*r.rows.length≤18*8:=Nat.mul_le_mul (by omega) hh
  change 5*r.ports.length+5+(readRows (r.ports.map s) r.rows).2≤165;omega

def readFile (s:E→Bool):List (Stored E)→Bool×ℕ
  | []=>(true,1)
  | r::rs=>let a:=readTable r s;let b:=readFile s rs;(a.1 && b.1,a.2+b.2+3)
theorem file_read (rs:List (Record E)) (s:E→Bool):
    (readFile s (rs.map emit)).1=rs.all (fun r=>r.lookup s):=by
  induction rs with|nil=>rfl|cons r rs ih=>simp [readFile,read_emit,ih]
theorem file_reads (rs:List (Record E)) (s:E→Bool) (short:∀r∈rs,r.ports.length≤3):
    (readFile s (rs.map emit)).2≤168*rs.length+1:=by
  induction rs with
  | nil=>simp [readFile]
  | cons r rs ih=>
    have a:=read_short r s (short r List.mem_cons_self)
    have b:=ih (fun v h=>short v (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,readFile,List.length_cons];omega

def putCells : List (List Bool×Bool)→ℕ
  | []=>1
  | b::bs=>3*b.1.length+4+putCells bs
def makeWords:ℕ→ℕ
  | 0=>2
  | n+1=>makeWords n+6*2^n+3
def writeTable (r:Record E):ℕ:=6*r.ports.length+7+makeWords r.ports.length+putCells r.rows+
    (8*r.ports.length+8)*r.rows.length

theorem put_short (rs:List (List Bool×Bool)) (h:∀r∈rs,r.1.length≤3):putCells rs≤13*rs.length+1:=by
  induction rs with
  | nil=>simp [putCells]
  | cons r rs ih=>
    have a:=h r List.mem_cons_self;have b:=ih (fun v m=>h v (List.mem_cons_of_mem _ m));simp only [putCells,List.length_cons];omega
theorem word_length (n:ℕ) (w:List Bool) (h:w∈words n):w.length=n:=by
  induction n generalizing w with
  | zero=>simpa [words] using h
  | succ n ih=>rcases List.mem_append.mp h with l|r <;>obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ‹_› <;>simp [ih x hx]
theorem write_short (r:Record E) (h:r.ports.length≤3):writeTable r≤450:=by
  have lens:(∀v∈r.rows,v.1.length≤3):=by rintro v m;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp m;exact (word_length _ w hw).le.trans h
  have put:=put_short r.rows lens
  have rows_:r.rows.length≤2^3:=by rw [Record.rows,List.length_map,rows_count];exact Nat.pow_le_pow_right (by decide) h
  have rt:r.rows.length≤8:=rows_
  have term:(8*r.ports.length+8)*r.rows.length≤32*8:=Nat.mul_le_mul (by omega) rt
  have small:makeWords r.ports.length≤53:=by interval_cases e:r.ports.length <;>decide
  unfold writeTable;omega
def writeFile (rs:List (Record E)):List (Stored E)×ℕ:=(rs.map emit,(rs.map writeTable).sum+3*rs.length+1)
theorem file_writes (rs:List (Record E)) (h:∀r∈rs,r.ports.length≤3):(writeFile rs).2≤453*rs.length+1:=by
  suffices hs:(rs.map writeTable).sum≤450*rs.length by unfold writeFile;omega
  induction rs with
  | nil=>simp
  | cons r rs ih=>have a:=write_short r (h r List.mem_cons_self);have b:=ih (fun z m=>h z (List.mem_cons_of_mem _ m))
                  simp only [List.map_cons,List.sum_cons,List.length_cons];omega

end Paper7.NativeHardPins.Tables
#print axioms Paper7.NativeHardPins.Tables.file_reads
#print axioms Paper7.NativeHardPins.Tables.file_writes

