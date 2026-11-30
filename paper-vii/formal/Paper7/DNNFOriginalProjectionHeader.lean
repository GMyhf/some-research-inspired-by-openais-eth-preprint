import Paper7.DNNFOriginalPublicRecordExecution

/-! The sparse public partition is part of the input. Both its endpoint
and its total use one more bit than a valid name: when the universe is
full, its cardinality is one greater than the largest legal name. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
open BitStream OrdinarySource OrdinaryFile DefinitionalCNF WordSimulation.MultiTape

structure Parameters where
  visible : ℕ
  hidden : ℕ
  width : ℕ
  prune : Bool
  deriving DecidableEq, Repr

def put (p : Parameters) (tail : Tape) : Tape :=
  let t:=p.visible+p.hidden
  let a:=addressWidth t
  unary a (unary (addressWidth p.visible) (unary p.width
    (low (a+1) t (low (a+1) p.visible (p.prune::tail)))))

def read (xs : Tape) : Option (Parameters × Tape) := do
  let (a,xs) ← readUnary xs
  let (v,xs) ← readUnary xs
  let (w,xs) ← readUnary xs
  let (total,xs) ← readLow (a+1) xs
  let (cut,xs) ← readLow (a+1) xs
  let (prune,tail) ← Codec.flag.parse xs
  if cut≤total ∧ a=addressWidth total ∧ v=addressWidth cut then
    return (⟨cut,total-cut,w,prune⟩,tail)
  else none

theorem count_fits (m n : ℕ) : m+n<2^(addressWidth (m+n)+1) ∧ m<2^(addressWidth (m+n)+1):=by
  have upper:=Nat.le_pow_clog (b:=2) (by decide) (m+n)
  change m+n≤2^addressWidth (m+n) at upper
  rw [pow_succ];have positive:=Nat.two_pow_pos (addressWidth (m+n));omega

theorem reads (p : Parameters) (tail : Tape) : read (put p tail)=some (p,tail):=by
  obtain ⟨m,n,w,b⟩:=p
  have fit:=count_fits m n
  simp [read,put,unary_inverse,low_inverse _ _ fit.1,low_inverse _ _ fit.2,Codec.flag]

def charge (p : Parameters) := 3*addressWidth (p.visible+p.hidden)+addressWidth p.visible+p.width+6

theorem bits (p : Parameters) (tail : Tape) : (put p tail).length=charge p+tail.length:=by
  simp only [put,unary_length,low_length,List.length_cons,charge];omega

theorem sparse (p : Parameters) (tail : Tape) :
    (put p tail).length≤tail.length+4*addressWidth (p.visible+p.hidden)+p.width+6:=by
  rw [bits];unfold charge
  have monotone:=width_mono (Nat.le_add_right p.visible p.hidden);omega

def description (p : Parameters) (s : Shape (Fin (p.visible+p.hidden))) (F : CNF (Fin (p.visible+p.hidden))) (tail : Tape) :=
  put p ((sourceCodec (address (p.visible+p.hidden))).put (s,F) tail)

def records (xs : Tape) : Option (List RecordSource.Fetch × Tape) := do
  let (p,rest) ← read xs
  let (⟨s,F⟩,tail) ← (sourceCodec (address (p.visible+p.hidden))).parse rest
  return (publicRecords p.visible p.hidden p.width (erased s) (F.map List.length) p.prune,tail)

theorem original_schedule (p : Parameters) (s : Shape (Fin (p.visible+p.hidden))) (F : CNF (Fin (p.visible+p.hidden))) (tail : Tape) :
    records (description p s F tail)=some (publicRecords p.visible p.hidden p.width (erased s) (F.map List.length) p.prune,tail):=by
  simp [records,description,reads,Codec.parse_put]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader.original_schedule
