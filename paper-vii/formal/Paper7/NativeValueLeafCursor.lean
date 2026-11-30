import Paper7.NativeValueLeafSubset

/-! The leaf cursor is the real low-endian mask ordinal. Its full and
empty boundaries share the same fixed ordinary membership program as
every interior prefix, even when the leaf has no edge. -/
noncomputable section
namespace Paper7.NativeValueOracle.LeafCursor
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages NativeBinary
open CircuitBlocks.Boundary.BlockEntry (digitOrder digits)
open scoped BigOperators
set_option maxHeartbeats 1500000

def ord {E:ℕ} (x:Fin E→Bool):ℕ:=((digitOrder E).symm x).val
def rev {E:ℕ} (x:Fin E→Bool):Fin E→Bool:=fun i=>x i.rev
theorem spells {E:ℕ} (x:Fin E→Bool):Weight.low (rev x)=List.ofFn x:=by
  apply congrArg List.ofFn;funext i;exact congrArg x (Fin.rev_rev i)
theorem ordinal {E:ℕ} (x:Fin E→Bool):FiniteThreshold.number (rev x)=ord x:=by
  let n:=FiniteThreshold.number (rev x)
  let i:Fin (2^E):=⟨n,FiniteThreshold.number_lt _⟩
  have e:List.ofFn x=List.ofFn (digitOrder E i):=(spells x).symm.trans ((Weight.low_value (rev x)).trans (low_digits E n))
  have equal:x=digitOrder E i:=List.ofFn_inj.mp e
  change n=((digitOrder E).symm x).val
  rw [equal,Equiv.symm_apply_apply]

structure Cursor where
  E:ℕ
  k:ℕ
  fit:k≤2^E
def Cursor.full (c:Cursor):Bool:=decide (c.k=2^c.E)
def Cursor.code (c:Cursor):Files.Word:=pair [c.full] (BitStream.low c.E c.k [])
abbrev Pair:=Σc:Cursor,Fin c.E→Bool
def Pair.file (p:Pair):Files.Word:=pair p.1.code (List.ofFn p.2)
def Pair.array (p:Pair):Weight.Array:=⟨p.1.E,1,1,fun _ _=>(p.1.k:FinitePrecision.Word p.1.E),0,0,rev p.2⟩
def Pair.allowed (p:Pair):Bool:=decide (ord p.2<p.1.k)

theorem membership:Prints Pair.file (fun p=>[p.allowed]):=by
  have s:=copy Pair.file
  have key:Prints Pair.file (fun p=>Weight.label 1 0 0):=constant Pair.file _
  have right:Prints Pair.file (fun p=>p.array.word):=by
    apply s.first.second.congr;intro p
    change _=PermissionCoordinateInput.words p.1.E 1 (fun _=>(p.1.k:FinitePrecision.Word p.1.E))
    simp only [PermissionCoordinateInput.words,List.range_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,encode_cast]
  have src:Prints Pair.file (fun p=>p.array.source):=key.both ((s.second.congr (fun p=>(spells p.2).symm)).both right)
  have less_:=src.then_ (Weight.letter.reindex Pair.array)
  apply (MaskFile.choose s.first.first (constant Pair.file [true]) less_).congr;intro p
  have bit:FiniteThreshold.number (rev p.2)=ord p.2:=ordinal p.2
  have small:ord p.2<2^p.1.E:=((digitOrder p.1.E).symm p.2).isLt
  have fit:=p.1.fit
  by_cases full:p.1.k=2^p.1.E
  · have h:p.1.full=true:=decide_eq_true full
    rw [if_pos h];apply congrArg (fun b=>[b]);exact (decide_eq_true (by omega:ord p.2<p.1.k)).symm
  · have h:p.1.full=false:=decide_eq_false full
    rw [if_neg (by simp only [h,Bool.false_eq_true,not_false_eq_true])]
    change [decide (FiniteThreshold.number (rev p.2)<((p.1.k:FinitePrecision.Word p.1.E)).val)]=[decide (ord p.2<p.1.k)]
    rw [bit,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:p.1.k<2^p.1.E)]

variable {α:Type} (node:α→Leaf) (k:α→ℕ) (fit:∀a,k a≤2^(node a).n.graph.E)
def cut (a:α):Cursor:=⟨(node a).n.graph.E,k a,fit a⟩
def keep (a:α) (x:(node a).assignment):Bool:=decide (ord x<k a)
def cursorFile (a:α):Files.Word:=(cut node k fit a).code
def witness (p:Contraction.Witness node):Pair:=⟨cut node k fit p.1.index_,(Contraction.mask_ node p).2⟩

include fit in
theorem range_sum (a:α):LeafSubset.sum_ node (keep node k) a=
    ∑i:Fin (k a),NativeCount.assignmentWeight (node a).network (digits _ i.val):=by
  let E:=(node a).n.graph.E;let G:=digitOrder E;let K:=k a
  let eqv:Fin K≃LeafSubset.Allowed node (keep node k) a:=
    {toFun:=fun i=>⟨G ⟨i.val,i.isLt.trans_le (fit a)⟩,by apply decide_eq_true;change (G.symm (G _)).val<K;rw [G.symm_apply_apply];exact i.isLt⟩
     invFun:=fun x=>⟨ord x.val,of_decide_eq_true x.property⟩
     left_inv:=fun i=>Fin.ext (congrArg (fun z:Fin (2^E)=>z.val) (G.symm_apply_apply ⟨i.val,i.isLt.trans_le (fit a)⟩))
     right_inv:=fun x=>Subtype.ext (G.apply_symm_apply x.val)}
  exact (Fintype.sum_equiv eqv (fun i:Fin K=>NativeCount.assignmentWeight (node a).network (digits E i.val))
    (fun x=>NativeCount.assignmentWeight (node a).network x.val) (fun _=>rfl)).symm

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      OneRound (CountBits.oracle F) (LeafSubset.file node (cursorFile node k fit))
        (fun q=>encode q.w (Contraction.Address.coordinate node q (q.leaf.φ
          (∑i:Fin (k q.index_),NativeCount.assignmentWeight q.leaf.network (digits q.E i.val))))):=by
  let ctx:=cursorFile node k fit
  have admit:Prints (LeafSubset.membership node ctx) (fun p=>[LeafSubset.tag node (keep node k) p]):=
    membership.reindex (witness node k fit)
  obtain ⟨F,member,count_⟩:=LeafSubset.original node ctx (keep node k) O std roots admit
  let s:=LeafSubset.file node ctx
  have input:Prints s (fun q=>Fields.bits (Fields.word (s q))):=(copy s).congr (fun q=>(Fields.bits_word _).symm)
  have width_:Prints s (fun q=>tally q.w):=(copy s).second.then_ (Contraction.layout node).second.second.first
  refine ⟨F,member,((count_word s (fun q=>Fields.word (s q)) (Contraction.Address.w node) F input width_).congr ?_)⟩
  intro q;apply congrArg (encode q.w);rw [count_,range_sum node k fit]

end Paper7.NativeValueOracle.LeafCursor
#print axioms Paper7.NativeValueOracle.LeafCursor.original
