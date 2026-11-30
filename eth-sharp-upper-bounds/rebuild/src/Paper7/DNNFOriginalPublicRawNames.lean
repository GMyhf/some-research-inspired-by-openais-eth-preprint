import Paper7.DNNFOriginalPublicRawBounds
import Paper7.DNNFOriginalPublicNormalizedHardware

/-! An ordinal addresses an actual original bag and its deterministic
local clause table. Invalid ordinals and a missing parent use empty
coordinate banks, including at the bridge to the empty root. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables Origins

def originalBag (s : Shape V) (k : ℕ) := ((paths s)[k]?.bind (bagAt s)).getD []

theorem physical_bag (s : Shape V) (k : Fin (paths s).length) : bagAt s ((paths s).get k)=some (originalBag s k.val):=by
  obtain ⟨b,hit⟩:= (members s ((paths s).get k)).mp ((paths s).get_mem k)
  simp only [originalBag,List.getElem?_eq_getElem k.isLt,Option.bind_some,←List.get_eq_getElem,hit,Option.getD_some]

theorem slot_raw (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (conn : s.asTree.connected) (primal : s.asTree.primal F)
    (size_:∀i,(s.asTree.atBag i).card≤w) (k : Fin (paths s).length) :
    StableFilter.BankAt (complete s F w) (bankPos s F w k.val) w (nameList (originalBag s k.val)) :=
  sorted_pins s F w conn primal size_ k _ (physical_bag s k)

theorem allowed_raw (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (conn : s.asTree.connected) (primal : s.asTree.primal F)
    (size_:∀i,(s.asTree.atBag i).card≤w) (k : Fin (paths s).length) (r : Fin (2^w)) :
    complete s F w (outAddr s F w k.val r.val)=F.all (requirement s k (valuation (nameList (originalBag s k.val)) w r.val)) :=
  (local_values s F w conn primal size_).2 k r _ (physical_bag s k)

inductive Side | child | parent deriving DecidableEq

def Side.pin : Side→Operand.Pin | .child=>.child | .parent=>.parent

def Side.source (side : Side) : Row w→Option ℕ
  | .leaf k=>if side=.child then some k else none
  | .edge c p _=>if side=.child then some c else p
  | .lift p=>if side=.child then none else p
  | .join k=>if side=.child then none else some k

def Side.ordinal (side : Side) (r : Option (Row w)):=r.bind side.source

theorem side_digit (side : Side) (r : Option (Row w)) (j : ℕ) :
    Operand.read side.pin j r=decide (side.ordinal r=some j):=by
  cases r with
  | none=>rfl
  | some row=>cases row <;> cases side <;> simp [Operand.read,Operand.digit,Operand.select,Side.pin,Side.ordinal,Side.source]

theorem one_lookup (n : ℕ) (x : Option ℕ) (f : ℕ→Bool) :
    (List.range n).any (fun k=>decide (x=some k) && f k)=x.elim false (fun k=>decide (k<n) && f k):=by
  cases x with
  | none=>simp
  | some k=>
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_range,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq,Option.elim_some]
    constructor
    · rintro ⟨j,fit,rfl,bit⟩;exact ⟨fit,bit⟩
    · rintro ⟨fit,bit⟩;exact ⟨k,fit,rfl,bit⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.slot_raw
