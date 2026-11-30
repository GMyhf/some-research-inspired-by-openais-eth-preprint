import Paper7.DNNFOriginalPublicPreparedMasks

/-! A masked lookup reads the actual B34 slots and the physically
generated mask digits. It then applies the sign stored at the actual
literal address. The result is the original signed literal value. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape Interpreter BagScan BooleanTree CounterCode.Stmt.Emitter OrdinaryFile.Writer

def inputLength (s : Shape (Fin m)) (F : CNF (Fin m)):=((sourceCodec (address m)).bits (s,F)).length
def basis (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=tableBase s (inputLength s F) (addressWidth m) w
def bankPos (s : Shape (Fin m)) (F : CNF (Fin m)) (w k : ℕ):=after (inputLength s F) (addressWidth m) w k
def originalRow (s : Shape (Fin m)) (F : CNF (Fin m)) (r j : ℕ):=literalBase (addressWidth m) s F r j
def nameList (raw : List (Fin m)):=(Coordinates.listing (Equiv.refl (Fin m)) raw.toFinset).values

theorem ready_slot {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w R : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw)
    (j : Fin w) (mem : ℤ→Bool) (ready : MaskTable.Ready (prepared s F w) mem (basis s F w) R w) :
    observed mem (originalRow s F r.val i.val) (location (bankPos s F w k.val) (addressWidth m) j.val) (addressWidth m)=
      decide ((nameList raw)[j.val]?=some ((F.get r).get i).1):=by
  have rawAddr:=original_bits s F r i
  have low : originalRow s F r.val i.val+addressWidth m < inputLength s F:=rawAddr.1
  have end_ : inputLength s F ≤ basis s F w:=original_stored ..
  have bag:=inside_bank s (inputLength s F) (addressWidth m) w k j
  exact (observed_same (prepared s F w) mem _ _ _ (basis s F w) (low.le.trans end_) bag ready.1).trans
    (observed_slot s F w r i k raw hit j)

theorem read_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w R row : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw)
    (mem : ℤ→Bool) (ready : MaskTable.Ready (prepared s F w) mem (basis s F w) R w) (active : row < R+R)
    (x b aw ww bitmap rows_ rw_ : Term d) (v : Fin d→ℕ)
    (xx:x.eval v=originalRow s F r.val i.val) (bb:b.eval v=bankPos s F w k.val) (aa:aw.eval v=addressWidth m)
    (sw:ww.eval v=w) (table_:bitmap.eval v=basis s F w) (rr:rows_.eval v=R) (nn:rw_.eval v=row) :
    (readMasked x b aw ww bitmap rows_ rw_).value v mem=valuation (nameList raw) w row ((F.get r).get i).1:=by
  rw [lookup_value,xx,bb,aa,sw,table_,rr,nn]
  apply Bool.eq_iff_iff.mpr
  simp only [valuation,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,seen,lit⟩
    have hit_:=ready_slot s F w R r i k raw hit ⟨j,hj⟩ mem ready
    exact ⟨j,hj,of_decide_eq_true (hit_.symm.trans seen),(ready.2 j hj row active).symm.trans lit⟩
  · rintro ⟨j,hj,seen,lit⟩
    exact ⟨j,hj,(ready_slot s F w R r i k raw hit ⟨j,hj⟩ mem ready).trans (decide_eq_true seen),
      (ready.2 j hj row active).trans lit⟩

def literalAt (x b a w bitmap R row : Term d):=
  Formula.binary (· == ·) (readMasked x b a w bitmap R row) (.bit (x.plus a))

theorem signed_bit (v : V→Bool) (l : Literal V) : (v l.1 == l.2)=literalValue v l:=by
  rcases l with ⟨x,b⟩;cases b <;> cases hx:v x <;> simp [literalValue,hx]

theorem signed_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w R row : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw)
    (mem : ℤ→Bool) (ready : MaskTable.Ready (prepared s F w) mem (basis s F w) R w) (active : row < R+R)
    (x b aw ww bitmap rows_ rw_ : Term d) (v : Fin d→ℕ)
    (xx:x.eval v=originalRow s F r.val i.val) (bb:b.eval v=bankPos s F w k.val) (aa:aw.eval v=addressWidth m)
    (sw:ww.eval v=w) (table_:bitmap.eval v=basis s F w) (rr:rows_.eval v=R) (nn:rw_.eval v=row) :
    (literalAt x b aw ww bitmap rows_ rw_).value v mem=literalValue (valuation (nameList raw) w row) ((F.get r).get i):=by
  have seen:=read_original s F w R row r i k raw hit mem ready active x b aw ww bitmap rows_ rw_ v xx bb aa sw table_ rr nn
  let addr:=originalRow s F r.val i.val+addressWidth m
  have original:=original_bits s F r i
  have inputBound : addr < inputLength s F:=original.1
  have old : prepared s F w addr=((F.get r).get i).2:=
    (stable _ (inputLength s F) (addressWidth m) w _ addr inputBound).trans original.2.2
  have signed_ : mem addr=((F.get r).get i).2:=(ready.1 addr (inputBound.trans_le (original_stored ..))).trans old
  rw [literalAt,Formula.binary_value,seen,UniformTableau.bit_value]
  change (_ == mem (x.eval v+aw.eval v:ℕ))=_
  rw [xx,aa,signed_]
  exact signed_bit _ _

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.signed_original
