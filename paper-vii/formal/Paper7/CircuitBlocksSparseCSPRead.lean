import Paper7.CircuitBlocksSparseCSPNumbered
import Paper7.CircuitBlocksDeployedQuery

/-! A fixed bounded stream program takes raw gate-ownership and dependency
boards and prints the complete ordered argument list of a predicate. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Reader
open Boundary Boundary.Source Boundary.BlockEntry
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages.Relativized

abbrev rawCell (A U i j : Term k) : Rel k := .read (numbered A U i j)

theorem raw_cell (A U i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (cap r : ℕ) (f : ℕ→ℕ→Bool)
    (ri : i.eval v<r) (cj : j.eval v<U.eval v) (room : A.eval v+r*U.eval v≤cap)
    (data_ : Board m (A.eval v) r (U.eval v) f) :
    (rawCell A U i j).holds v m cap ↔ f (i.eval v) (j.eval v)=true := by
  change (numbered A U i j).eval v<cap ∧ m ((numbered A U i j).eval v)=true ↔ _
  rw [numbered_value, and_iff_right ((within _ _ _ _ _ ri cj).trans_le room),data_ _ ri _ cj]

def arg (W U D R S row : Term k) : Rel k :=
  let stride:=U.plus (.constant 1)
  .ex W (.and (rawCell D.up U.up row.up index)
    (.ex stride.up (.and (rawCell R.up.up stride.up.up index.up index) (.read (S.up.up.plus index)))))

theorem picked (W U D R S row : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (cap : ℕ)
    (x : Shape) (j : Fin x.v) (Y : Fin (arity x.owners x.program (x.predicateBlock j))→Bool)
    (r : Fin x.I) (belongs : x.predicate r=j)
    (w_:W.eval v=x.w) (u_:U.eval v=x.w+x.g) (rv:row.eval v=r.val)
    (ds:D.eval v+x.g*(x.w+x.g)≤cap) (rs:R.eval v+(x.w+x.g+1)*(x.w+x.g+1)≤cap)
    (ss:S.eval v+(x.w+x.g+1)≤cap)
    (deps:Board m (D.eval v) x.g (x.w+x.g) (valueAt x.program))
    (rank:RankBoard m (R.eval v) (x.w+x.g) (marks x.owners x.program (x.predicateBlock j)))
    (bits_:∀k,m (S.eval v+k.val:ℕ)=Y k) :
    let in_ : x.name r∈x.scope j := (mem_scope x j _).mpr ⟨r,rfl,belongs⟩
    (arg W U D R S row).holds v m cap ↔ Y (portOrder x.owners x.program (x.predicateBlock j) (x.pin j ⟨x.name r,in_⟩))=true := by
  let u:=x.w+x.g
  let home:=x.predicateBlock j
  let s:=x.name r
  let inside : s∈x.scope j := (mem_scope x j s).mpr ⟨r,rfl,belongs⟩
  let p:=x.pin j ⟨s,inside⟩
  let pos:=portOrder x.owners x.program home p
  let e:=r.castAdd (x.v+1)
  have gate : Placed.record x.program e=.input s := by
    rw [Shape.program,record_rows];simp [e,Shape.readAt,SparseCSP.row,s]
  have address (t : Fin x.w) : valueAt x.program r.val t.val=decide (s=t) := by
    have z:=intended x.program e (.inl t)
    rw [gate] at z;exact z
  have pos_ : pos.val=CompactRank.count (marks x.owners x.program home) s.val := by
    rw [show pos=portOrder x.owners x.program home p from rfl,port_rank,pin_signal];rfl
  have small : pos.val<u+1 := by
    have h:=pos.isLt
    change pos.val<CompactRank.count (marks x.owners x.program home) u at h
    have tot:=Ordinal.bound (marks x.owners x.program home) u;omega
  let stride:=U.plus (.constant 1)
  have st : stride.eval v=u+1 := by change U.eval v+1=u+1;rw [u_]
  have cell1 (i:ℕ) (hi:i<W.eval v) : (rawCell D.up U.up row.up index).holds (extend v i) m cap ↔ s.val=i := by
    have iw : i<x.w := w_ ▸ hi
    have dec: (decide (s=(⟨i,iw⟩ : Fin x.w)))=true ↔ s.val=i := by simp [Fin.ext_iff]
    have C:=raw_cell D.up U.up row.up index (extend v i) m cap x.g (valueAt x.program)
    rw [Term.lifted,Term.lifted,Term.lifted,index_value,u_,rv] at C
    exact (C (by dsimp [Shape.g];omega) (by omega) ds deps).trans ((address ⟨i,iw⟩) ▸ dec)
  have cell2 (i z:ℕ) (hi:i<x.w) (hz:z<u+1) :
      (rawCell R.up.up stride.up.up index.up index).holds (extend (extend v i) z) m cap ↔
        CompactRank.count (marks x.owners x.program home) i=z := by
    have C:=raw_cell R.up.up stride.up.up index.up index (extend (extend v i) z) m cap (u+1)
      (fun q t=>decide (CompactRank.count (marks x.owners x.program home) q=t))
    simp only [Term.lifted,index_value,st] at C
    exact (C (by dsimp [u];omega) hz rs rank).trans (by simp)
  have bit (i z:ℕ) (hz:z<u+1) :
      (Rel.read (S.up.up.plus index)).holds (extend (extend v i) z) m cap ↔ m (S.eval v+z:ℕ)=true := by
    have loc:(S.up.up.plus index).eval (extend (extend v i) z)=S.eval v+z := by
      change S.up.up.eval (extend (extend v i) z)+index.eval (extend (extend v i) z)=_
      simp only [Term.lifted,index_value]
    change _<cap ∧ m _=true ↔ _
    rw [loc,and_iff_right (by dsimp [u] at hz;omega)]
  change (∃ i<W.eval v, (rawCell D.up U.up row.up index).holds (extend v i) m cap ∧
    ∃ z<stride.up.eval (extend v i), (rawCell R.up.up stride.up.up index.up index).holds (extend (extend v i) z) m cap ∧
    (Rel.read (S.up.up.plus index)).holds (extend (extend v i) z) m cap) ↔ Y pos=true
  constructor
  · rintro ⟨i,hi,dep_,z,hz,rk,bv⟩
    obtain rfl: s.val=i := (cell1 i hi).mp dep_
    rw [Term.lifted,st] at hz
    have hz' : pos.val=z := pos_.trans ((cell2 _ _ s.isLt hz).mp rk)
    subst z
    exact (bits_ pos) ▸ (bit _ _ small).mp bv
  · intro yes
    have hi : s.val<W.eval v := w_.symm ▸ s.isLt
    refine ⟨s.val,hi,(cell1 _ hi).mpr rfl,pos.val,by rwa [Term.lifted,st],
      (cell2 _ _ s.isLt small).mpr pos_.symm,(bit _ _ small).mpr ((bits_ pos).trans yes)⟩

end Paper7.CircuitBlocks.SparseCSP.Reader
#print axioms Paper7.CircuitBlocks.SparseCSP.Reader.picked
