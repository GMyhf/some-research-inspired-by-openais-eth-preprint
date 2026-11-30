import Paper7.NativeGeometryUnpackLoop
import Paper7.NativeOriginalFilteredMoment

/-! Derive both working arrays from the actual retained physical
coordinates. Bounds follow from the original layout, including sparse
omitted slots; neither array is an extra source input. -/
namespace Paper7.NativeOriginalGeometryUnpack
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem index_small {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (small:d<a)
    (p:Fin B) (g:Fin groups) (r:Tile d) (j:Fin (L.cols p g r)):
    L.indices p g r j<2^(a-d):=by
  have phys:=L.physical p g r j
  have col:=(G.colSlot p (L.colAt p ⟨g,r,j⟩)).isLt
  have exponents:d+1+(a-d)=a+1:=by omega
  have bound:2^(d+1)*L.indices p g r j<2^(d+1)*2^(a-d):=by
    rw [←pow_add,exponents]
    have enlarged:2^a≤2^(a+1):=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos (d+1))).mp bound

theorem from_physical {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (small:d<a)
    (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (source indexAt tileAt:ℕ) (m:ℤ→Bool)
    (inputfit:source+(a+1)*N ≤ indexAt) (banks:indexAt+(a+1)*N≤tileAt)
    (raw:∀j:Fin N,view m (source+(a+1)*j.val) (a+1)=
      (BitStream.low (a+1) (G.colSlot p (L.colAt p ⟨g,order j⟩)).val []).reverse):
    let out:=rows 0 m (NativeGeometryUnpack.loopRows (d+1) (a-d) source indexAt tileAt N)
    (∀j:ℕ,j < indexAt → out j=m j) ∧
    view out indexAt (N*(a+1))=NativeMoment.indexFile (a+1) N
      (NativeOriginalFilteredMoment.indices L p g order) ∧
    view out tileAt (N*(d+1))=NativeMoment.indexFile (d+1) N
      (NativeOriginalFilteredMoment.tiles L p g order):=by
  have width:d+1+(a-d)=a+1:=by omega
  have result_:=NativeGeometryUnpack.loop_value (d+1) (a-d) source indexAt tileAt N
    (NativeOriginalFilteredMoment.tiles L p g order) (NativeOriginalFilteredMoment.indices L p g order) m
  rw [width] at result_
  refine result_ ?_ ?_ inputfit banks ?_
  · exact NativeOriginalFilteredMoment.tile_bound L p g order
  · intro j hj
    rw [NativeOriginalFilteredMoment.indices,NativeMoment.natFile,dif_pos hj]
    exact index_small L small p g (order ⟨j,hj⟩).1 (order ⟨j,hj⟩).2
  · intro j hj
    simp only [NativeOriginalFilteredMoment.tiles,NativeOriginalFilteredMoment.indices,
      NativeMoment.natFile,dif_pos hj]
    have actual:=raw ⟨j,hj⟩
    rw [L.physical] at actual
    exact actual

#print axioms index_small
#print axioms from_physical
end Paper7.NativeOriginalGeometryUnpack
