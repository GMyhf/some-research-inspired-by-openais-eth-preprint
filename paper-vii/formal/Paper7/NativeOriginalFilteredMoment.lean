import Paper7.NativeOriginalMomentFile

/-! Filtering one original list of all real local columns recovers
exactly the specified original tile measurement. -/
namespace Paper7.NativeOriginalFilteredMoment
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
open scoped BigOperators

def indices {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g):ℕ→ℕ:=NativeMoment.natFile (fun j=>L.indices p g (order j).1 (order j).2)
def tiles {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g):ℕ→ℕ:=NativeMoment.natFile (fun j=>(order j).1.val)
def bits {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g) (X:Cols L p g→Bool):ℕ→Bool:=NativeMoment.boolFile (fun j=>X (order j))

theorem measurement (R:Type) [CommRing R] {a B d groups N:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (r:Tile d) (count:ℕ) (X:Cols L p g→Bool):
    NativeMoment.moment R N count (indices L p g order)
      (fun j=>bits L p g order X j && decide (tiles L p g order j=r.val))=
      SelectedRows.measurement L (R:=R) p g r count X:=by
  unfold NativeMoment.moment
  rw [←Fin.sum_univ_eq_sum_range]
  have printed:(∑j:Fin N,if bits L p g order X j.val && decide (tiles L p g order j.val=r.val)
        then ((indices L p g order j.val):R)^count else 0)=
      ∑c:Cols L p g,if X c && decide (c.1.val=r.val) then (L.indices p g c.1 c.2:R)^count else 0:=by
    simp only [indices,tiles,bits,NativeMoment.natFile,NativeMoment.boolFile,dif_pos (Fin.isLt _)]
    exact order.sum_comp (fun c:Cols L p g=>
      if X c && decide (c.1.val=r.val) then (L.indices p g c.1 c.2:R)^count else 0)
  rw [printed,Fintype.sum_sigma]
  rw [Finset.sum_eq_single r]
  · simp only [decide_true,Bool.and_true,SelectedRows.measurement,bitR,mul_ite,mul_one,mul_zero]
  · intro r' _ ne
    have values:r'.val≠r.val:=fun h=>ne (Fin.ext h)
    simp only [values,decide_false,Bool.and_false,Bool.false_eq_true,if_false,Finset.sum_const_zero]
  · intro absent
    exact (absent (Finset.mem_univ r)).elim

theorem index_bound {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups)
    (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (j:ℕ) (hj:j<N):
    indices L p g order j<2^a:=by
  rw [indices,NativeMoment.natFile,dif_pos hj]
  exact NativeMoment.original_index_bound L p g (order ⟨j,hj⟩).1 (order ⟨j,hj⟩).2

theorem tile_bound {a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups)
    (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g) (j:ℕ) (hj:j<N):
    tiles L p g order j<2^(d+1):=by
  rw [tiles,NativeMoment.natFile,dif_pos hj]
  exact (order ⟨j,hj⟩).1.isLt

#print axioms measurement
end Paper7.NativeOriginalFilteredMoment
