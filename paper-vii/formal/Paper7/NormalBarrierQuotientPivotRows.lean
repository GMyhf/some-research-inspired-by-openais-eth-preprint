import Paper7.NormalBarrierQuotientWordRows

/-! Uniform Boolean file operations for finding a binary row's first
nonzero coordinate and for serializing each Gaussian pivot record. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.PivotRows
open QuadraticVerifier RankReduction.Tape BinaryBasis
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open PermissionBareRecordRelation CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def row (v : Row k) := ShiftVector.bytes (entry v)
def mark (v : Row k) := List.ofFn (fun i:Fin k=>decide (findPivot v=some i))
def item (a : Item k) := Files.pair (ShiftVector.bytes (unit a.1)) (row a.2)
def listing : List (Item k)→Word
  | []=>[]
  | a::as=>Files.pair (item a) (listing as)
def fresh (v : Row k) := match findPivot v with | none=>[] | some i=>[(i,v)]

theorem list_size (as : List (Item k)) : (listing as).length=(6*k+3)*as.length := by
  induction as with
  | nil=>simp [listing]
  | cons a as ih=>simp only [listing,NativeDfsLeaf.Product.pair_size,item,row,ShiftVector.size,ih,List.length_cons];ring

theorem list_append (as bs : List (Item k)) : listing (as++bs)=listing as++listing bs := by
  induction as with
  | nil=>rfl
  | cons a as ih=>simp only [List.cons_append,listing,ih,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem first_iff (v : Row k) (i : Fin k) :
    findPivot v=some i ↔ entry v i≠0 ∧ ∀ j : Fin k, j.val < i.val → entry v j = 0 := by
  unfold findPivot;rw [List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq,List.length_finRange,List.getElem_finRange,Bool.not_eq_true',decide_eq_false_iff_not,not_not]
  constructor
  · rintro ⟨on,j,hj,eq_,before⟩
    refine ⟨on,?_⟩;intro u low
    have us : u.val<j := by have eqv:=congrArg Fin.val eq_;change j=i.val at eqv;omega
    exact before u.val us
  · rintro ⟨on,before⟩
    exact ⟨on,i.val,i.isLt,rfl,fun j hj=>before ⟨j,hj.trans i.isLt⟩ hj⟩

def atFirst : Rel 2 := .and (.read index) (.not (.ex index (.read index)))
theorem cell (q : Row k) (i : Fin k) : memory (row q) (i.val:ℤ)=true ↔ entry q i≠0 := by
  have size : (row q).length=k := ShiftVector.size _
  have hit:=memory_at (row q) ⟨i.val,size.symm ▸ i.isLt⟩
  change memory (row q) (i.val:ℤ)=_ at hit
  rw [hit]
  simp only [row,ShiftVector.bytes,List.get_eq_getElem,List.getElem_ofFn]
  change bit (entry q i)=true ↔ entry q i≠0
  rcases field_zero_or_one (entry q i) with z|z <;>rw [z] <;>decide

structure Task where
  k : ℕ
  q : Row k
def src (p : Task) := row p.q
theorem src_size (p : Task) : (src p).length=p.k := ShiftVector.size _

theorem marked : Prints src (fun p=>mark p.q) := by
  let g := fun p (i:Fin (src p).length)=>decide (findPivot p.q=some (⟨i.val,(src_size p ▸ i.isLt)⟩:Fin p.k))
  have go := WordRows.mapWord atFirst src g (by
    intro p i
    have len : (src p).length=p.k := ShiftVector.size _
    let u : Fin p.k := ⟨i.val,len ▸ i.isLt⟩
    change _ ↔ decide (findPivot p.q=some u)=true
    rw [decide_eq_true_eq,first_iff]
    simp only [atFirst,Rel.holds,index_value]
    have bound : i.val < (src p).length+1 := Nat.lt_succ_of_lt i.isLt
    rw [and_iff_right bound,show memory (src p) (i.val:ℤ)=true ↔ entry p.q u≠0 from cell p.q u]
    apply and_congr_right;intro _
    constructor
    · intro none j low
      by_contra nz
      exact none ⟨j.val,low,by have:=j.isLt;omega,(cell p.q j).mpr nz⟩
    · rintro zeros ⟨j,low,_,on⟩
      let y : Fin p.k := ⟨j,low.trans u.isLt⟩
      exact (cell p.q y).mp on (zeros y low))
  apply go.congr
  intro p;apply List.ext_getElem
  · simp [src,row,mark,ShiftVector.size]
  · intro j _ _;simp only [List.getElem_ofFn,g,mark]

theorem contains : Prints src (fun p=>[(findPivot p.q).isSome]) := by
  apply primitive _ _ (put (.ex WordRows.width (.read index)));intro p
  dsimp only;rw [one_];apply congrArg List.singleton
  apply determined
  change (∃j<(src p).length,j<(src p).length+1 ∧ memory (src p) (j:ℤ)=true) ↔ _
  have ln : (src p).length=p.k := ShiftVector.size _
  cases e : findPivot p.q with
  | none=>
    constructor
    · rintro ⟨j,jk,_,nz⟩
      let i : Fin p.k := ⟨j,ln ▸ jk⟩
      exact False.elim ((cell p.q i).mp nz (find_none _ e i))
    · simp
  | some i=>
    refine ⟨fun _=>rfl,fun _=>⟨i.val,ln.symm ▸ i.isLt,by have:=i.isLt;omega,?_⟩⟩
    exact (cell p.q i).mpr (first_iff _ i |>.mp e).1

theorem new_file : Prints src (fun p=>listing (fresh p.q)) := by
  let candidate := fun p : Task=>Files.pair (Files.pair (mark p.q) (row p.q)) []
  have ordinary : Prints src candidate := (marked.both (copy src)).both (constant src [])
  apply (NativeDfsLeaf.MaskFile.choose contains ordinary (constant src [])).congr
  intro p;cases h : findPivot p.q with
  | none=>simp [h,fresh,listing]
  | some i=>
    have m : mark p.q=ShiftVector.bytes (unit i) := by
      unfold mark ShiftVector.bytes;apply congrArg List.ofFn;funext j;by_cases eq_:i=j <;>simp [h,unit,bit,eq_]
    simp [h,fresh,candidate,listing,item,m]

end Paper7.NormalBarrier.QuotientRecovery.PivotRows
#print axioms Paper7.NormalBarrier.QuotientRecovery.PivotRows.new_file

