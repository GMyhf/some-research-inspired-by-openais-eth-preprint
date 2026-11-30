import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! Physically unpack a retained binary column coordinate into its
tile residue and a zero-extended within-tile index using only copies
and explicit zero rows. No numeric decoding oracle is present. -/
namespace Paper7.NativeGeometryUnpack
open NativeBinary NativeBinaryGeometrySplit WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code (lo hi source indexAt tileAt:ℕ):List Row:=
  zeroRows lo indexAt++copyRows hi source (indexAt+lo)++copyRows lo (source+hi) tileAt

theorem value (lo hi source indexAt tileAt r q:ℕ) (m:ℤ→Bool)
    (residue:r<2^lo) (quotient:q<2^hi) (inputfit:source+(lo+hi) ≤ indexAt)
    (banks:indexAt+(lo+hi)≤tileAt)
    (raw:view m source (lo+hi)=(BitStream.low (lo+hi) (r+2^lo*q) []).reverse):
    let out:=rows 0 m (code lo hi source indexAt tileAt)
    (∀j:ℕ,(j < indexAt ∨ indexAt+(lo+hi)≤j) → (j < tileAt ∨ tileAt+lo≤j) → out j=m j) ∧
    view out indexAt (lo+hi)=(BitStream.low (lo+hi) q []).reverse ∧
    view out tileAt lo=(BitStream.low lo r []).reverse:=by
  let m1:=rows 0 m (zeroRows lo indexAt)
  let m2:=rows 0 m1 (copyRows hi source (indexAt+lo))
  let m3:=rows 0 m2 (copyRows lo (source+hi) tileAt)
  have whole:view m source
      ((BitStream.low hi q []).reverse++(BitStream.low lo r []).reverse).length=
      (BitStream.low hi q []).reverse++(BitStream.low lo r []).reverse:=by
    simp only [List.length_append,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
    rw [Nat.add_comm hi lo]
    exact raw.trans (physical_parts lo hi r q residue)
  have pieces:=view_split m source (BitStream.low hi q []).reverse (BitStream.low lo r []).reverse whole
  simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero] at pieces
  have old1 (j:ℕ) (hj:j < indexAt):m1 j=m j:=map_old lo _ _ indexAt _ m j hj
  have old2 (j:ℕ) (hj:j < indexAt):m2 j=m j:=
    (copy_other hi source (indexAt+lo) j m1 (Or.inl (by omega))).trans (old1 j hj)
  have sourceHigh:view m1 source hi=(BitStream.low hi q []).reverse:=by
    apply Eq.trans ?_ pieces.1
    apply view_congr;intro j hj;exact old1 _ (by omega)
  have sourceLow:view m2 (source+hi) lo=(BitStream.low lo r []).reverse:=by
    apply Eq.trans ?_ pieces.2
    apply view_congr;intro j hj;exact old2 _ (by omega)
  have zero:view m2 indexAt lo=List.replicate lo false:=by
    have same:view m2 indexAt lo=view m1 indexAt lo:=by
      apply view_congr;intro j hj
      exact copy_other hi source (indexAt+lo) (indexAt+j) m1 (Or.inl (by omega))
    rw [same,zero_value,low_zero]
  have high:view m2 (indexAt+lo) hi=(BitStream.low hi q []).reverse:=
    (copy_value hi source (indexAt+lo) m1 (Or.inl (by omega))).trans sourceHigh
  have index_:view m2 indexAt (lo+hi)=(BitStream.low (lo+hi) q []).reverse:=by
    rw [view_append,zero,high]
    have ext:=padded_zero_extension hi lo q quotient
    rw [Nat.add_comm hi lo] at ext
    exact ext.symm
  have keptIndex:view m3 indexAt (lo+hi)=view m2 indexAt (lo+hi):=by
    apply view_congr;intro j hj
    exact copy_other lo (source+hi) tileAt (indexAt+j) m2 (Or.inl (by omega))
  have tile_:view m3 tileAt lo=(BitStream.low lo r []).reverse:=
    (copy_value lo (source+hi) tileAt m2 (Or.inl (by omega))).trans sourceLow
  dsimp only
  simp only [code,rows_append]
  refine ⟨?_,keptIndex.trans index_,tile_⟩
  intro j indexAway tileAway
  exact (copy_other lo (source+hi) tileAt j m2 tileAway).trans
    ((copy_other hi source (indexAt+lo) j m1 (by omega)).trans
      (map_outside lo _ _ indexAt _ m j (by omega)))

def codeT (lo hi source indexAt tileAt:Term k):Family k:=
  .seq (.seq (zeroTemplate lo indexAt) (copyTemplate hi source (indexAt.plus lo)))
    (copyTemplate lo (source.plus hi) tileAt)

theorem printed (lo hi source indexAt tileAt:Term k) (v:Fin k→ℕ):
    (codeT lo hi source indexAt tileAt).rows v=
      code (lo.eval v) (hi.eval v) (source.eval v) (indexAt.eval v) (tileAt.eval v):=by
  simp only [codeT,Family.rows,zero_template,copy_template,Term.plus,Term.eval,Bin.eval,code]

#print axioms value
#print axioms printed
end Paper7.NativeGeometryUnpack
