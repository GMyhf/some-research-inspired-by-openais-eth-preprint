import Paper7.RegionSquareFamily
import Paper7.RegionSquareDirectory
/-! Physically test the signed literals in one original clause against its
ordered private occurrence bits and the current complete public assignment. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files CircuitBlocks.SparseCSP NativeBinary NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

structure Scan where
  values:Word
  positive:Word
  negative:Word
  plen:positive.length=values.length
  nlen:negative.length=values.length

abbrev Scan.n (s:Scan):=s.values.length
def Scan.bits (s:Scan):Word:=s.values++(s.positive++s.negative)
def Scan.file (s:Scan):Word:=pair s.values (pair s.positive s.negative)
def W:Term 1:=.var 0
def R:Rel 1:=.ex W (.or (.and (.read index) (.read (W.up.plus index)))
    (.and (.not (.read index)) (.read ((W.up.plus W.up).plus index))))
def cap:Term 1:=(W.plus W).plus W

theorem Scan.cells (s:Scan) (i:Fin s.n):
    memory s.bits i.val=s.values[i.val] ∧
    memory s.bits (s.n+i.val:ℕ)=s.positive[i.val]?.getD false ∧
    memory s.bits (s.n+s.n+i.val:ℕ)=s.negative[i.val]?.getD false:=by
  let m:=memory s.bits
  have pair1:=view_split m 0 s.values (s.positive++s.negative) (memory_view s.bits)
  rw [Nat.zero_add] at pair1
  have pair2:=view_split m s.n s.positive s.negative pair1.2
  have cell (a n:ℕ) (v:Word) (same:view m a n=v) (i:Fin n):m (a+i.val:ℕ)=v[i.val]?.getD false:=by
    have h:=congrArg (fun bs:Word=>bs[i.val]?.getD false) same
    rw [view_ofFn] at h
    simpa only [List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some] using h
  have a:=cell 0 s.n s.values pair1.1 i
  have b:=cell s.n s.n s.positive (by simpa only [s.plen] using pair2.1) i
  have tail:view m (s.n+s.n) s.n=s.negative:=by simpa only [s.plen,s.nlen] using pair2.2
  exact ⟨by simpa only [Nat.zero_add,List.getElem?_eq_getElem i.isLt,Option.getD_some] using a,
    b,cell (s.n+s.n) s.n s.negative tail i⟩

theorem Scan.means (s:Scan):R.holds (![s.n]) (memory s.bits) (cap.eval (![s.n])) ↔
    satRow s.values s.positive s.negative=true:=by
  change (∃i<s.n,((i<s.n+s.n+s.n ∧ memory s.bits i=true) ∧
    s.n+i<s.n+s.n+s.n ∧ memory s.bits (s.n+i:ℕ)=true) ∨
    (¬(i<s.n+s.n+s.n ∧ memory s.bits i=true)) ∧
    s.n+s.n+i<s.n+s.n+s.n ∧ memory s.bits (s.n+s.n+i:ℕ)=true) ↔ _
  rw [satRow,decide_eq_true_eq]
  have one (i:Fin s.n):((i.val<s.n+s.n+s.n ∧ memory s.bits i.val=true) ∧
    s.n+i.val<s.n+s.n+s.n ∧ memory s.bits (s.n+i.val:ℕ)=true) ∨
    (¬(i.val<s.n+s.n+s.n ∧ memory s.bits i.val=true)) ∧
    s.n+s.n+i.val<s.n+s.n+s.n ∧ memory s.bits (s.n+s.n+i.val:ℕ)=true ↔
    (s.values[i.val]=true ∧ s.positive[i.val]?.getD false=true) ∨
    (s.values[i.val]=false ∧ s.negative[i.val]?.getD false=true):=by
    have bounds:=i.isLt
    obtain ⟨x,y,z⟩:=s.cells i
    rw [x,y,z,and_iff_right (by omega:i.val<s.n+s.n+s.n),
       and_iff_right (by omega:s.n+i.val<s.n+s.n+s.n),and_iff_right (by omega:s.n+s.n+i.val<s.n+s.n+s.n)]
    cases s.values[i.val] <;> simp
  exact ⟨fun ⟨i,hi,h⟩=>⟨⟨i,hi⟩,(one ⟨i,hi⟩).mp h⟩,fun ⟨i,hi⟩=>⟨i.val,i.isLt,(one i).mpr hi⟩⟩

theorem scan_file:Prints Scan.file (fun s=>[satRow s.values s.positive s.negative]):=by
  let rd:=copy Scan.file
  let ns:=fun s:Scan=>![s.n]
  have n:Prints Scan.file (fun s=>tally s.n):=rd.first.length_
  have p:=frame Scan.file (by decide:1≤252) ns Scan.bits (fun j=>by fin_cases j;exact n)
    (rd.first.append (rd.second.first.append rd.second.second))
  obtain ⟨D,o,f,A,e,clock,run_⟩:=physical (by decide:1≤252) (.empty:Family 1) (put R) (W.plus (.constant 1)) cap
  apply p.raw clock;intro s
  have y:=run_ (ns s) s.bits (Nat.zero_lt_succ _)
  simp only [Family.rows,rows,one_] at y
  apply y.trans;congr 1
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using s.means)

def Block.record (q:Block b) (j:Fin q.clauses):=pair (q.mask j true) (q.mask j false)
def Block.literals (q:Block b):=pair (tally q.clauses) (directory q.record)
def Block.source (q:Block b):=pair q.shape.partition.original q.literals
def Block.problem (q:Block b) (y:Fin (publicWidth b)→Bool):Problem:=
  ⟨q.shape,pair q.literals (List.ofFn y),q.eval y⟩

structure Read where
  b:ℕ
  q:Block b
  y:Fin (publicWidth b)→Bool
  j:Fin q.clauses
  xs:Word
  aligned:xs.length=(q.shape.scope j).length

def Read.input (z:Read):=(z.q.problem z.y).call z.j z.xs
def Read.scan (z:Read):Scan:=⟨z.xs++List.ofFn z.y,z.q.mask z.j true,z.q.mask z.j false,
    by rw [mask_size,List.length_append,List.length_ofFn,z.aligned],
    by rw [mask_size,List.length_append,List.length_ofFn,z.aligned]⟩
theorem literal_file:Prints Read.input (fun z=>[(z.q.eval z.y z.j z.xs)]):=by
  let rd:=copy Read.input
  have clause:Prints Read.input (fun z=>z.q.record z.j):=
    read_directory Read.input (fun z=>z.q.clauses) (fun z=>z.q.record) Read.j rd.first.first.first rd.second.first rd.first.first.second
  have src:Prints Read.input (fun z=>z.scan.file):=(rd.second.second.append rd.first.second).both (clause.first.both clause.second)
  exact src.then_ (scan_file.reindex Read.scan)

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.scan_file
#print axioms Paper7.RegionHierarchy.Square.literal_file
