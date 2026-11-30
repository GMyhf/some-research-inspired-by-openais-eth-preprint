import Paper7.DNNFOriginalPublicRoutedBanks
import Paper7.DNNFOriginalPublicStableBridge

/-! Each normalization stage has a measured physical interval for both
stable passes. The first persistent bank contains all removed names;
the second contains the coordinates after exactly the indicated prefix. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

def span (w a : ℕ):=(w+1)*(w*(a+1))
def storedAt (b w a : ℕ):=b+w*(w*(a+1))
def windowAt (z w a k : ℕ):=z+k*(span w a+span w a)
def edgeSet (side : Side) (s : Shape (Fin m)) (w i : ℕ):=chosenSet s (side.ordinal ((generate w (postorder s))[i]?))
def dropList (s : Shape (Fin m)) (w i : ℕ):=diffNames (Equiv.refl _) (edgeSet .child s w i) (edgeSet .parent s w i)
def afterDrop (s : Shape (Fin m)) (w i h : ℕ):=(Coordinates.listing (Equiv.refl _) (edgeSet .child s w i\((dropList s w i).take h).toFinset)).values

def ResultAt (mem : ℤ→Bool) (s : Shape (Fin m)) (w i h b : ℕ):=
  StableFilter.BankAt mem (storedAt b w (addressWidth m)) w (dropList s w i) ∧
  StableFilter.BankAt mem (storedAt (b+span w (addressWidth m)) w (addressWidth m)) w (afterDrop s w i h)

theorem span_end (b w a : ℕ) : location (storedAt b w a) a w=b+span w a:=by
  unfold storedAt span location
  rw [Nat.succ_mul];omega

theorem next_window (z w a k : ℕ):windowAt z w a (k+1)=windowAt z w a k+span w a+span w a:=by
  simp only [windowAt,Nat.succ_mul];omega

theorem windows_sorted (z w a : ℕ):Monotone (windowAt z w a):=fun _ _ h=>Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem kept_result {s : Shape (Fin m)} (x y : ℤ→Bool) (z w i h : ℕ) (known : ResultAt y s w i h (windowAt z w (addressWidth m) (i*(w+1)+h)))
    (save:agree (windowAt z w (addressWidth m) (i*(w+1)+h+1)) x y):
    ResultAt x s w i h (windowAt z w (addressWidth m) (i*(w+1)+h)):=by
  rw [next_window] at save
  constructor
  · apply StableFilter.transfer _ y x _ _ _ _ (fun k hk=>(save k hk).symm) known.1
    rw [span_end];exact Nat.le_add_right ..
  · apply StableFilter.transfer _ y x _ _ _ _ (fun k hk=>(save k hk).symm) known.2
    rw [span_end]

theorem bank_end {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (b : Term d)
    (i : ℕ) (fit:i<Operand.rowCount (postorder s).length w):
    location (rowBank (b.eval v) w (addressWidth m) i) (addressWidth m) w≤(g.gridEnd b).eval v:=by
  have upto:=Nat.mul_le_mul_right (w*(addressWidth m+1)) fit
  rw [Nat.succ_mul] at upto
  simp only [Geometry.gridEnd,Geometry.rowTotal,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.events,geo.width,geo.digits]
  change b.eval v+i*(w*(addressWidth m+1))+w*(addressWidth m+1)≤b.eval v+Operand.rowCount (postorder s).length w*(w*(addressWidth m+1))
  omega

def Geometry.bankTerm (g : Geometry d) (b i : Term d):=b.plus (i.times (g.width.times g.slotWidth))
def Geometry.spanTerm (g : Geometry d):=(g.width.plus (.constant 1)).times (g.width.times g.slotWidth)
def Geometry.tile (g : Geometry d):=g.spanTerm.plus g.spanTerm
def Geometry.pairBase (g : Geometry d):=
  let i:Term (d+2):=(Term.var (Fin.last d)).up
  let h:Term (d+2):=.var (Fin.last (d+1))
  g.afterBanks.up.up.plus (((i.times (g.width.plus (.constant 1)).up.up).plus h).times g.tile.up.up)
def Geometry.sourceBank (g : Geometry d) (side : Side):=
  let i:Term (d+2):=(Term.var (Fin.last d)).up
  let b:=match side with | .child=>g.output | .parent=>g.parents
  b.up.up.plus (i.times (g.width.times g.slotWidth).up.up)
def Geometry.pairJob (g : Geometry d):=StableFilter.bridge (g.sourceBank .child) (g.sourceBank .parent) g.pairBase
  g.width.up.up g.digits.up.up (.var (Fin.last (d+1)))

theorem pair_addresses {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i h : ℕ) :
    let e:=extend (extend v i) h
    (g.sourceBank .child).eval e=rowBank (g.output.eval v) w (addressWidth m) i ∧
    (g.sourceBank .parent).eval e=rowBank (g.parents.eval v) w (addressWidth m) i ∧
    g.pairBase.eval e=windowAt (g.afterBanks.eval v) w (addressWidth m) (i*(w+1)+h):=by
  simp only [Geometry.sourceBank,Geometry.pairBase,Geometry.tile,Geometry.spanTerm,Geometry.slotWidth,
    Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last,geo.width,geo.digits,rowBank,windowAt,span,and_self]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.pair_addresses
