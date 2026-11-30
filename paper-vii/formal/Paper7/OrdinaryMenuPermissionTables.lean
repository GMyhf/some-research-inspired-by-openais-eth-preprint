import Paper7.OrdinaryMenuPermissionPoints
import Paper7.AlgebraNativePublicCNF
import Paper7.FinitePrecisionOrdinaryMenu
/-! A single physical occurrence type for every sign input. Read the signs
from the actual clauses at their row and column positions. The literal
unit extensions and the public geometry remain common to the whole cube. -/
noncomputable section
namespace Paper7.OrdinaryMenuPermission
open SourceSeats SourceHost SourceFormula NativeNetwork NativeSigns DefinitionalCNF CNFCloning OrdinaryPermissions
open scoped Classical BigOperators
variable {A X:Type} [CommRing A] [Fintype X]
def readSign (S F:CNF X) (p:Position S):Bool:=
  ((((F[p.1.val]?).getD [])[p.2.val]?).map Prod.snd).getD false
omit [Fintype X] in
theorem read_own (S:CNF X) (y:FixedClause.Signs S):readSign S (FixedClause.repaint S y)=y:=by
  funext p;rcases p with ⟨i,j⟩
  simp [readSign,FixedClause.repaint,i.isLt]
omit [Fintype X] in
theorem original_file (S F:CNF X) (eq_:incidences S=incidences F):FixedClause.repaint S (readSign S F)=F:=by
  obtain ⟨y,rfl⟩:=FixedClause.repaint_mem S F eq_;rw [read_own]
def signed (S F:CNF X):OrdinaryMenu.Tensors (sideOwner S) A:=
  fun v x=>MvPolynomial.eval (fun p=>(raw S p (readSign S F):A)) (NativeSigns.tables S v x)
theorem value (S F:CNF X) (eq_:incidences S=incidences F):
    contraction (subdivide (sideOwner S) (signed (A:=A) S F))=(Nat.card (model F):A):=by
  have result:=NativeSigns.actual_count (A:=A) S (readSign S F)
  rw [original_file S F eq_,NativeSigns.net,subdivision] at result
  simp only [original,map_sum,map_prod] at result
  rw [subdivision,Nat.card_eq_fintype_card]
  exact result
theorem physical {a h r:ℕ} (S F:CNF X) (eq_:incidences S=incidences F)
    (l:Nodes S→Word a r) (c:Position S→Word a r):
    contraction (OrdinaryMenu.graph (h:=h) (sideOwner S) l c (signed (A:=A) S F))=(Nat.card (model F):A):=by
  rw [OrdinaryMenu.original_count];exact value S F eq_
open PermanentEncoding HCSwitch HCPermissions
variable {n K a r h:ℕ} (root:Fin (N n)) (rep:Edge (Full n)→Fin K)
abbrev fixed:=hard root rep (fun _ _=>false)
def permission (G:Fin (N n)→Fin (N n)→Bool):=signed (A:=A) (fixed root rep) (hard root rep G)
def choice (z:Bool):Fin (N n)→Fin (N n)→Bool:=if z then successor n else fun _ _=>false
theorem original (l:Nodes (fixed root rep)→Word a r) (c:Position (fixed root rep)→Word a r)
    (G:Fin (N n)→Fin (N n)→Bool) (loops:∀i,G i i=false):
    contraction (OrdinaryMenu.graph (h:=h) (sideOwner (fixed root rep)) l c (permission (A:=A) root rep G))=
      (Nat.card (GlobalParityHamiltonianHard.Supported G):A):=by
  rw [←represented root rep G loops];exact physical (fixed root rep) _ (same root rep _ _) l c
theorem opposite (l:Nodes (fixed root rep)→Word a r) (c:Position (fixed root rep)→Word a r) (b:Bool):
    contraction (OrdinaryMenu.graph (h:=h) (sideOwner (fixed root rep)) l c (permission (A:=A) root rep (choice b)))=(b.toNat:A):=by
  calc _=(Nat.card (model (hard root rep (choice b))):A):=physical (h:=h) (fixed root rep) _ (same root rep _ _) l c
       _=_:=by
         cases b
         · rw [choice,if_neg (by decide),empty];rfl
         · rw [choice,if_pos rfl,unique];rfl
end Paper7.OrdinaryMenuPermission
#print axioms Paper7.OrdinaryMenuPermission.original_file
#print axioms Paper7.OrdinaryMenuPermission.opposite
