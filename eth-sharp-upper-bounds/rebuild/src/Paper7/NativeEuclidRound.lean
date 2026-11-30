import Paper7.NativeEuclidDivision
import Paper7.NativeBinaryCopy

namespace Paper7.NativeEuclidRound
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def bAt (w a:Term h):Term h:=a.plus w
def active (w a dst work:Term h):Family h:=
  .seq (PermissionDivisionPrinter.emitter w a (bAt w a) work)
    (.seq (copyTemplate w (NativeEuclidDivision.quotient w work) dst)
      (.seq (copyTemplate w (bAt w a) a)
        (copyTemplate w (PermissionEuclideanSweep.output w work) (bAt w a))))

theorem copied_else (w src dst p len:ℕ) (m:ℤ→Bool) (disj:p+len≤dst ∨ dst+w≤p):
    view (rows 0 m (copyRows w src dst)) p len=view m p len:=by
  apply view_congr
  intro i hi
  exact copy_other _ _ _ _ _ (by omega)

theorem active_computed (w a dst work:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (pos:0<y) (xw:x<2^w.eval v) (yw:y<2^w.eval v)
    (space:dst.eval v+w.eval v≤a.eval v) (fit:a.eval v+2*w.eval v≤work.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((active w a dst work).rows v)
    (∀j:ℕ,j<dst.eval v → out j=m j) ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (x/y) [] ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) y [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (x%y) []:=by
  let one:=rows 0 m ((PermissionDivisionPrinter.emitter w a (bAt w a) work).rows v)
  let q:=(NativeEuclidDivision.quotient w work).eval v
  let r:=(PermissionEuclideanSweep.output w work).eval v
  let two:=rows 0 one (copyRows (w.eval v) q (dst.eval v))
  let three:=rows 0 two (copyRows (w.eval v) (a.eval v+w.eval v) (a.eval v))
  have qr:=NativeEuclidDivision.qlater w work v
  have rr:=PermissionEuclideanSweep.later w work v
  have divided:=NativeEuclidDivision.both w a (bAt w a) work v m x y pos xw yw (by omega)
    (by change a.eval v+w.eval v+w.eval v≤_;omega) ax by_
  have qone:view one q (w.eval v)=BitStream.low (w.eval v) (x/y) []:=divided.2.1
  have rone:view one r (w.eval v)=BitStream.low (w.eval v) (x%y) []:=divided.2.2
  have bone:view one (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []:=
    (below_view m one (work.eval v) _ _ divided.1 (by omega)).trans by_
  have qtwo:view two (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (x/y) []:=
    (copy_value _ _ _ one (Or.inr (by dsimp [q] at *;omega))).trans qone
  have btwo:view two (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []:=
    (copied_else _ _ _ _ _ one (Or.inr (by omega))).trans bone
  have rtwo:view two r (w.eval v)=BitStream.low (w.eval v) (x%y) []:=
    (copied_else _ _ _ _ _ one (Or.inr (by dsimp [r] at *;omega))).trans rone
  have athree:view three (a.eval v) (w.eval v)=BitStream.low (w.eval v) y []:=
    (copy_value _ _ _ two (Or.inr le_rfl)).trans btwo
  have rthree:view three r (w.eval v)=BitStream.low (w.eval v) (x%y) []:=
    (copied_else _ _ _ _ _ two (Or.inr (by dsimp [r] at *;omega))).trans rtwo
  have qthree:view three (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (x/y) []:=
    (copied_else _ _ _ _ _ two (Or.inl space)).trans qtwo
  simp only [active,Family.rows,rows_append,copy_template,bAt,Term.plus,Term.eval,Bin.eval]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact (copy_other _ _ _ _ three (Or.inl (by omega))).trans
      ((copy_other _ _ _ _ two (Or.inl (by omega))).trans
        ((copy_other _ _ _ _ one (Or.inl hj)).trans (divided.1 j (by omega))))
  · exact (copied_else _ _ _ _ _ three (Or.inl (by omega))).trans qthree
  · exact (copied_else _ _ _ _ _ three (Or.inl le_rfl)).trans athree
  · exact (copy_value _ _ _ three (Or.inr (by dsimp [r] at *;omega))).trans rthree

end Paper7.NativeEuclidRound
#print axioms Paper7.NativeEuclidRound.active_computed
