import Paper7.RegionSquareBlock
import Paper7.RegionSquareFoldStep
/-! Source and nested queries for the actual public/private enumeration. The
same ordinal file selects the original block and then its individual clauses. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files CircuitBlocks.SparseCSP
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteThreshold
open scoped BigOperators

def wordWidth (b:ℕ):=NativeIntegerCRT.width (b+2)
def Instance.source (s:Instance):Word:=pair (tally s.b) (directory (fun i=>(s.block i).source))
def Instance.publicAt (s:Instance) (j:ℕ):s.Shared:=digits (publicWidth s.b) j
def Instance.valAt (s:Instance) (y:s.Shared) (j:ℕ):ℕ:=if h:j<s.b then s.entry y ⟨j,h⟩ else 0
def Instance.row (s:Instance) (y:s.Shared):=∏i:Fin s.b,s.entry y i
def Instance.inner (s:Instance) (y:s.Shared):Fold.Source:=⟨s.b,wordWidth s.b,pair s.source (List.ofFn y),s.valAt y⟩
def Instance.outer (s:Instance):Fold.Source:=⟨2^publicWidth s.b,wordWidth s.b,s.source,fun j=>s.row (s.publicAt j)⟩

theorem width_file {α:Type} (src:α→Word) (b:α→ℕ) (nr:Prints src (fun z=>tally (b z))):
    Prints src (fun z=>tally (wordWidth (b z))):=by
  have B:=nr.successor.successor
  let ns:=fun z=>NativeCRTAllPrimes.params (b z+2)
  have fld (i:Fin 1):Prints src (fun z=>tally (ns z i)):=by fin_cases i;exact B
  exact (term src (by decide:1≤252) ns fld NativeCRTAllPrimes.widthT).congr
    (fun z=>congrArg tally (NativeCRTAllPrimes.width_value (b z+2)))

theorem count_file {α:Type} (src:α→Word) (b:α→ℕ) (nr:Prints src (fun z=>tally (b z))):
    Prints src (fun z=>tally (2^publicWidth (b z))):=by
  have w:=NativePublicNumbers.logarithm_from src (fun z=>b z+1) (fun _=>Nat.zero_lt_succ _) nr.successor
  have room:Prints src (fun z=>tally (2*(b z+1))):=by
    apply (nr.successor.append nr.successor).congr;intro z
    rw [show 2*(b z+1)=(b z+1)+(b z+1) by omega];exact (List.replicate_add ..).symm
  exact NativePublicNumbers.power_from src (fun z=>publicWidth (b z)) (fun z=>2*(b z+1)) (fun z=>public_count _) w room

theorem outer_file:Prints Instance.source (fun s=>s.outer.file):=by
  let rd:=copy Instance.source
  exact (count_file _ Instance.b rd.first).both ((width_file _ Instance.b rd.first).both rd)

structure Public where
  s:Instance
  j:Fin (2^publicWidth s.b)
def Public.input (z:Public):=z.s.outer.request z.j.val
def Public.y (z:Public):=z.s.publicAt z.j.val

theorem public_file:Prints Public.input (fun z=>(z.s.inner z.y).file):=by
  let rd:=copy Public.input
  have B:Prints Public.input (fun z=>tally z.s.b):=rd.first.first
  have t:=NativePublicNumbers.logarithm_from _ (fun z:Public=>z.s.b+1) (fun _=>Nat.zero_lt_succ _) B.successor
  have y:=NativePublicNumbers.binary_from Public.input (fun z=>publicWidth z.s.b) (fun z=>z.j.val) (fun z=>z.j.isLt) t rd.second
  exact B.both ((width_file _ _ B).both (rd.first.both y))

structure Cell where
  s:Instance
  y:s.Shared
  i:Fin s.b
def Cell.input (z:Cell):=(z.s.inner z.y).request z.i.val
def Cell.problem (z:Cell):=(z.s.block z.i).problem z.y

theorem cell_file:Prints Cell.input (fun z=>z.problem.source):=by
  let rd:=copy Cell.input
  have block:Prints Cell.input (fun z=>(z.s.block z.i).source):=
    read_directory Cell.input (fun z=>z.s.b) (fun z i=>(z.s.block i).source) Cell.i
      rd.first.first.first rd.second rd.first.first.second
  exact block.first.both (block.second.both rd.first.second)

theorem cell_answer:Prints (fun z:Cell=>pair z.problem.output z.input) (fun z=>(z.s.inner z.y).reply z.i.val):=by
  let src:=fun z:Cell=>pair z.problem.output z.input
  let y:=fun z:Cell=>z.s.entry z.y z.i
  have signed:Prints src (fun z=>NativeJetInteger.sign (y z:ℤ)::(Arithmetic.bits (wordWidth z.s.b) (y z)).reverse):=
    (copy src).first
  have raw:=signed.then_ (dropOne (fun z:Cell=>NativeJetInteger.sign (y z:ℤ)) (fun z=>(Arithmetic.bits (wordWidth z.s.b) (y z)).reverse))
  apply (raw.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun z:Cell=>(Arithmetic.bits (wordWidth z.s.b) (y z)).reverse))).congr
  intro z;simp only [Function.comp_apply,List.reverse_reverse];change Arithmetic.bits _ (y z)=Arithmetic.bits _ (if h:z.i.val<z.s.b then z.s.entry z.y ⟨z.i.val,h⟩ else 0)
  rw [dif_pos z.i.isLt];rfl

theorem inner_value (s:Instance) (y:s.Shared):(s.inner y).acc true s.b=s.row y:=by
  have each (j:ℕ):(s.inner y).acc true j=∏i∈Finset.range j,s.valAt y i:=by
    induction j with
    | zero=>simp [Fold.Source.acc,Fold.unit]
    | succ j ih=>rw [Fold.Source.acc,Finset.prod_range_succ,ih];rfl
  rw [each,←Fin.prod_univ_eq_prod_range];unfold Instance.row
  exact Finset.prod_congr rfl (fun i _=>dif_pos i.isLt)

theorem outer_value (s:Instance):s.outer.acc false s.outer.n=s.count:=by
  have each (j:ℕ):s.outer.acc false j=∑i∈Finset.range j,s.row (s.publicAt i):=by
    induction j with
    | zero=>simp [Fold.Source.acc,Fold.unit]
    | succ j ih=>rw [Fold.Source.acc,Finset.sum_range_succ,ih];rfl
  rw [each,←Fin.sum_univ_eq_sum_range,slice]
  let e:=wordEquiv (publicWidth s.b)
  have eq (j:Fin (2^publicWidth s.b)):s.publicAt j.val=e.symm j:=by
    apply number_injective
    have id_:=congrArg Fin.val (e.apply_symm_apply j)
    change number (e.symm j)=j.val at id_
    exact (number_digits _ _ j.isLt).trans id_.symm
  change (∑j:Fin (2^publicWidth s.b),s.row (s.publicAt j.val))=∑y:s.Shared,s.row y
  simp_rw [eq];exact e.symm.sum_comp s.row

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.cell_file
#print axioms Paper7.RegionHierarchy.Square.inner_value
#print axioms Paper7.RegionHierarchy.Square.outer_value
