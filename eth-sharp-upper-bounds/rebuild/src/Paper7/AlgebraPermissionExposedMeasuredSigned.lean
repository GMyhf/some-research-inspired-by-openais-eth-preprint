import Paper7.AlgebraPermissionExposedSignedSerializer
import Paper7.AlgebraPermissionExposedWidthRun

/-! From the true measured number of old variables and the requested
number of singleton fillers, the serializer computes the standard
header width and prints the exact entire file. -/
namespace Paper7.PermissionExposedMeasuredSigned
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer PermissionExposedLinkBlocks
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def high (cap:Term d):=cap.plus (.constant 1)
def mass (V m H k u:Term d):=(((coreVars V H k).plus u).plus ((coreVars m H k).plus u)).plus (.constant 1)
theorem mass_value (V m H k u:Term d) (v:Fin d→ℕ):
    (mass V m H k u).eval v=(V.eval v+H.eval v*k.eval v+u.eval v)+(m.eval v+H.eval v*k.eval v+u.eval v)+1:=by
  simp only [mass,coreVars,Term.plus,Term.times_value,Term.eval,Bin.eval]
def program (a:Layout d) (V H x y z u dst cap:Term d):Family d:=
  PermissionExposedWidthRun.program (PermissionExposedSignedSerializer.program a.up V.up H.up x.up y.up z.up u.up (idx d) dst.up cap.up)
    (high cap) (mass V a.rows_ H (lengthT x y z) u) cap

theorem prior {cap dst:ℕ} {xs:List Bool} {m mid out:ℤ→Bool} (frozen:agree (cap+1) mid m) (writes:Writes cap dst xs mid out):
    Writes cap dst xs m out:=⟨writes.1,fun i hi outside=>(writes.2 i hi outside).trans (frozen i (Nat.lt_succ_of_le hi))⟩

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V H x y z u dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+(PermissionIndexedFile.write (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v))).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionIndexedFile.write (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v))) m
      (rows 0 m ((program a V H x y z u dst cap).rows v)):=by
  let k:=lengthT x y z;let s:=mass V a.rows_ H k u;let b:=high cap
  let A:=PermissionExposedSignedSerializer.program a.up V.up H.up x.up y.up z.up u.up (idx d) dst.up cap.up
  let q:=rows 0 m ((PermissionExposedWidthRun.prepare b s).rows v)
  let w:=Nat.clog 2 (s.eval v);let t:=extend v w
  have lv (p:Term d):p.up.eval t=p.eval v:=Term.lifted ..
  have kw:(lengthT x.up y.up z.up).eval t=k.eval v:=by rw [len_eval,lv,lv,lv];exact (len_eval ..).symm
  have ks:k.eval v=length (x.eval v) (y.eval v) (z.eval v):=len_eval ..
  have pos:0<s.eval v:=by rw [mass_value];omega
  obtain ⟨kept,run⟩:=PermissionExposedWidthRun.run A b s cap v m pos
  have before:agree (cap.eval v+1) q m:=kept
  have ready:=PermissionExposedSourceLocation.lift (retained h (fun i hi=>before i (by omega))) w
  have value_:s.eval v=namesCount F (k.eval v)+u.eval v+
      (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v)).length+1:=by
    rw [mass_value,used,occ,h.rows_,declarations,namesCount,ports,ks]
  have width_:(idx d).eval t=width (namesCount F ((lengthT x.up y.up z.up).eval t)+u.up.eval t)
      (target F (x.up.eval t) (y.up.eval t) (z.up.eval t) (u.up.eval t)).length:=by
    rw [show (idx d).eval t=w from idx_eval ..,kw,lv,lv,lv,lv];exact congrArg (Nat.clog 2) value_
  have out:=PermissionExposedSignedSerializer.printed F three a.up V.up H.up x.up y.up z.up u.up (idx d) dst.up cap.up t q ready
    ((lv _).trans used) ((lv _).trans occ) width_ (by change a.end_.up.eval t≤_;rw [lv,lv];exact space)
    (by rw [lv,lv,lv,lv,lv,lv];exact room)
  let bytes:=fun X Y Z U=>PermissionIndexedFile.write (target F X Y Z U)
  have same:bytes (x.up.eval t) (y.up.eval t) (z.up.eval t) (u.up.eval t)=bytes (x.eval v) (y.eval v) (z.eval v) (u.eval v):=by rw [lv,lv,lv,lv]
  change Writes _ _ (bytes _ _ _ _) _ _ at out
  rw [same] at out
  have writes:Writes (cap.eval v) (dst.eval v) (PermissionIndexedFile.write (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v))) q
      (rows 0 q (A.rows t)):=by simpa only [lv] using out
  exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (by omega) run (prior before writes)

#print axioms printed
end Paper7.PermissionExposedMeasuredSigned
