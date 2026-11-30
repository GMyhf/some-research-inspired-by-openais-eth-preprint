import Paper7.AlgebraPermissionExposedOrderedRaw
import Paper7.AlgebraPermissionExposedFrameNormalize

/-! The framed payload is defined from the actual native outputs at
their varying original precisions. Either a raw child or a raw full
probe may be returned independently at each public query. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionExposedOracleFrames
open FinitePrecision DefinitionalCNF CNFCloning PermissionTransferRank PermissionTransferTables PermissionTransferReadSource
  PermissionTransferIndices NativeBinary PermissionExposedOrderedRaw PermissionExposedGeometry PermissionExposedOrderedReplies
  PermissionExposedReturnedSource PermissionExposedFrameNormalize PermissionExposedRun PermissionTransferPublicSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
noncomputable def widthAt (u:Sample h) (p P dt:ℕ):=precision (query_ F u) p P dt
noncomputable def word (u:Sample h) (g:Geometry (query_ F u)) (full:Bool) (j p P dt:ℕ):Word (widthAt F u p P dt):=
  let pol:=fun _:ExposureSeats.Units g.slot=>true
  if full then probe (query_ F u) g pol else child (query_ F u) g pol j

noncomputable def file (g:∀u:Sample h,Geometry (query_ F u)) (full:Sample h→Bool) (j p P dt i:ℕ):List Bool:=
  if e:i<nrow h then let u:=axes h ⟨i,e⟩;encode (widthAt F u p P dt) (word F u (g u) (full u) j p P dt) else []
noncomputable def minusOne (p P dt i:ℕ):ℕ:=
  if e:i<nrow h then widthAt F (axes h ⟨i,e⟩) p P dt-1 else 0

theorem actual (g:∀u:Sample h,Geometry (query_ F u)) (full:Sample h→Bool) (j p P dt i:ℕ) (hi:i<nrow h):
    let k:=minusOne F p P dt i;let value:=data_ h (sample F) i
    k+1≤PermissionExposedOrderedRaw.bound n F.length h p P dt ∧ value.natAbs<2^k ∧
      file F g full j p P dt i=encode (k+1) (signed h value:Word (k+1)):=by
  let u:=axes h ⟨i,hi⟩;let width:=widthAt F u p P dt;let k:=width-1;let y:=sample F u
  have rr:=raw F u (g u) j p P dt
  have hp:0<width:=rr.1
  have restore:k+1=width:=by dsimp only [k];omega
  have upper:width≤PermissionExposedOrderedRaw.bound n F.length h p P dt:=capacity F u p P dt
  have mag:2*y.natAbs<2^width:=rr.2.1
  have range_:y.natAbs<2^k:=by rw [←restore,pow_succ] at mag;omega
  have actual_:word F u (g u) (full u) j p P dt=(signed h y:Word width):=by
    rw [cast_];unfold word;split
    · exact rr.2.2.2
    · exact rr.2.2.1
  have kk:minusOne F p P dt i=k:=by simp only [minusOne,dif_pos hi];rfl
  have yy:data_ h (sample F) i=y:=by simp only [data_,dif_pos hi];rfl
  have head:file F g full j p P dt i=encode width (word F u (g u) (full u) j p P dt):=by simp only [file,dif_pos hi];rfl
  dsimp only
  refine ⟨(congrArg (·+1) kk).le.trans (restore.le.trans upper),?_,?_⟩
  · rw [yy,kk];exact range_
  · let enc:=fun n:ℕ=>encode n (signed h y:Word n)
    exact head.trans ((congrArg (encode width) actual_).trans
      ((congrArg enc (restore.symm.trans (congrArg (·+1) kk.symm))).trans
        (congrArg (fun a:ℤ=>encode (minusOne F p P dt i+1) (signed h a:Word (minusOne F p P dt i+1))) yy.symm)))

#print axioms actual
end Paper7.PermissionExposedOracleFrames
