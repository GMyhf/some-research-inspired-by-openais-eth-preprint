import Paper7.DNNFOriginalPublicMaskTable
import Paper7.DNNFOriginalPublicLocated

/-! Each mask lookup is tied to the real sorted slots and the actual
original literal. Present-name equality rules out padded slots. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan OrdinaryFile.Writer

theorem observed_slot {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m))
    (hit : bagAt s ((paths s).get k)=some raw) (j : Fin w) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let d:=literalBase a s F r.val i.val
    let f:=location (after xs.length a w k.val) a j.val
    let K:=(Coordinates.listing (Equiv.refl (Fin m)) raw.toFinset).values
    observed (prepared s F w) d f a=decide (K[j.val]?=some ((F.get r).get i).1):=by
  let a:=addressWidth m
  let x:=literalBase a s F r.val i.val
  let f:=location (after ((sourceCodec (address m)).bits (s,F)).length a w k.val) a j.val
  let t:=x+a+(f+1+a)
  have target:=slot_at s F w r i k raw hit j t (Nat.le_add_left ..)
  have val:=exact_match (prepared s F w) x f t a (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact val.symm.trans target

theorem observed_same (old new_ : ℤ→Bool) (x f a t : ℕ) (hd : x+a≤t) (hf : f+1+a≤t)
    (equal : ∀i<t,new_ i=old i) : observed new_ x f a=observed old x f a:=by
  have X (j : Fin a):new_ (x+j.val:ℕ)=old (x+j.val:ℕ):=equal _ (by have:=j.isLt;omega)
  have Y (j : Fin a):new_ (f+1+j.val:ℕ)=old (f+1+j.val:ℕ):=equal _ (by have:=j.isLt;omega)
  simp only [observed,equal f (by omega),X,Y]

def tableBase (s : Shape V) (L a w : ℕ):=after L a w (paths s).length
theorem original_stored (s : Shape V) (L a w : ℕ) : L≤tableBase s L a w:=Nat.le_add_right ..
theorem inside_bank (s : Shape V) (L a w : ℕ) (k : Fin (paths s).length) (j : Fin w) :
    location (after L a w k.val) a j.val+1+a≤tableBase s L a w:=by
  let c:=stepSize a w
  have row:=Nat.mul_le_mul_right (a+1) (show j.val+1≤w from j.isLt)
  rw [Nat.succ_mul] at row
  have pad : w*(a+1)≤c:=by dsimp [c,stepSize];rw [Nat.succ_mul];omega
  have next:=Nat.mul_le_mul_right c (show k.val+1≤(paths s).length from k.isLt)
  rw [Nat.succ_mul] at next
  change L+k.val*c+j.val*(a+1)+1+a≤L+(paths s).length*c
  omega

def valuation (K : List (Fin m)) (w row : ℕ) (x : Fin m):=
  (List.range w).any (fun j=>decide (K[j]?=some x) && row.testBit j)

def readMasked (x b a w bitmap R row : Term d) : Formula d:=.any w (let j:=Term.var (Fin.last d)
  Formula.binary (· && ·) (eqSlot x.up (b.up.plus (Term.bin .stride j a.up)) a.up)
    (.bit (MaskTable.operand bitmap.up R.up j row.up)))

theorem lookup_value (x b a w bitmap R row : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (readMasked x b a w bitmap R row).value v m=(List.range (w.eval v)).any (fun j=>
      observed m (x.eval v) (location (b.eval v) (a.eval v) j) (a.eval v) &&
        m (MaskTable.address (bitmap.eval v) (R.eval v) j (row.eval v))):=by
  simp only [readMasked,Formula.any_value,Formula.binary_value,slot_observed,UniformTableau.bit_value,MaskTable.operand_value,
    Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,location]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.observed_slot
