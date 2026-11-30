import Paper7.NativeMomentBinaryFile
import Paper7.NativeWordJetCoordinates
import Paper7.FinitePrecisionSelectedRows

/-! Original sparse physical tile indices, including omitted slots,
feed the actual ordinary moment machine. Output coordinates are the
creation ring's original extension-by-jet basis coordinates. -/
namespace Paper7.NativeMoment
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  PermissionCompanionPolynomial PermissionJetProductCell PermissionJetRingRegisters
  CircuitLanguages NativeFinite MainReconstruction Polynomial FinitePrecision
  NativePackets NativeTiles FiniteTiles ModeLabels
open scoped Polynomial BigOperators

def natFile {N:ℕ} (index:Fin N→ℕ) (j:ℕ):ℕ:=if h:j<N then index ⟨j,h⟩ else 0
def boolFile {N:ℕ} (bits:Fin N→Bool) (j:ℕ):Bool:=if h:j<N then bits ⟨j,h⟩ else false

theorem fin_moment (R:Type) [CommRing R] {N:ℕ} (count:ℕ)
    (index:Fin N→ℕ) (bits:Fin N→Bool):
    moment R N count (natFile index) (boolFile bits)=
      ∑j:Fin N,if bits j then (index j:R)^count else 0:=by
  unfold moment
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [natFile,boolFile,dif_pos j.isLt]

theorem map_moment {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    (N count:ℕ) (index:ℕ→ℕ) (bits:ℕ→Bool):
    φ (moment R N count index bits)=moment S N count index bits:=by
  simp only [moment,map_sum,apply_ite,map_pow,map_natCast,map_zero]

theorem original_index_bound {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups)
    (p:Fin B) (g:Fin groups) (r:Tile d) (j:Fin (L.cols p g r)):
    L.indices p g r j<2^a:=by
  have physical:=L.physical p g r j
  have upper:=(G.colSlot p (L.colAt p ⟨g,r,j⟩)).isLt
  have stride:1≤2^(d+1):=Nat.one_le_two_pow
  have product:L.indices p g r j≤2^(d+1)*L.indices p g r j:=by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (L.indices p g r j) stride
  omega

theorem original_measurement (R:Type) [CommRing R]
    {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups)
    (p:Fin B) (g:Fin groups) (r:Tile d) (count:ℕ) (bits:SelectedRows.Cols L p g→Bool):
    moment R (L.cols p g r) count (natFile (L.indices p g r)) (boolFile (fun j=>bits ⟨r,j⟩))=
      SelectedRows.measurement L (R:=R) p g r count bits:=by
  rw [fin_moment]
  simp only [SelectedRows.measurement,SelectedRows.bitR,mul_ite,mul_one,mul_zero]

theorem original_binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B d groups:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (L:TileMap G d groups) (p:Fin B) (g:Fin groups) (r:Tile d)
        (count:ℕ) (bits:SelectedRows.Cols L p g→Bool),
        let N:=L.cols p g r
        let xs:=sourceFile a N (natFile (L.indices p g r)) (boolFile (fun j=>bits ⟨r,j⟩))
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let source:=RawFamily.binarySource (by decide : 6≤252) ![w,ell,n,a,N,count] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (accumulator w n a N) (n+1) q i) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm i,q)
              (SelectedRows.measurement L (R:=NativeWords.Word (NativeOrder.Coeff f ell) w) p g r count bits)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=binary_file
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B d groups f hm degree G L p g r count bits
  have bounded:∀j,j<L.cols p g r → natFile (L.indices p g r) j<2^a:=by
    intro j hj
    rw [natFile,dif_pos hj]
    exact original_index_bound L p g r ⟨j,hj⟩
  have result_:=values w ell n a (L.cols p g r) count f hm degree
    (natFile (L.indices p g r)) (boolFile (fun j=>bits ⟨r,j⟩)) bounded
  dsimp only at result_ ⊢
  intro q i
  have coord_:=result_ q i
  rw [←map_moment (NativeWordJet.equiv (AdjoinRoot f) w ell),
    NativeWordJet.original_coordinate,original_measurement] at coord_
  exact coord_

#print axioms original_binary_file
end Paper7.NativeMoment
