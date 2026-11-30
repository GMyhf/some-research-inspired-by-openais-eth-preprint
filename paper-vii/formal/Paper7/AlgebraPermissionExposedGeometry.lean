import Paper7.AlgebraPermissionExposedWord
import Paper7.AlgebraPermissionUniversalLinearGeometry
import Paper7.AlgebraPermissionClauseDegrees

/-! Instantiate the genuine nonreflected four-seat host from the
measured signed CNF itself at the linear source scale. -/
namespace Paper7.PermissionExposedGeometry
open DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats
  PermissionUniversalLinearSize PermissionUniversalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (G:CNF V)
def s:ℕ:=Fintype.card V+G.length
def m:ℕ:=2*Fintype.card (Position G)
def k:ℕ:=width (s G) (m G)-2
def b:ℕ:=copies (exp (s G) (m G)) (width (s G) (m G))

structure Geometry where
  l:Nodes G→Word (k G+2) 64
  c:Position G→Word (k G+2) 64
  slot:Position G×Bool↪Segment (k G) 64 (b G)
  core:∀v,l v 0=0
  good:∀e,Core (cell (seat (slot e) 0))
  load:∀q,cell (seat (slot q) 0)=originalClass (sideOwner G) l c q

theorem mass_eq:Fintype.card (Seat (k G+2) 64 (b G))=mass (exp (s G) (m G)):=by
  rw [show k G+2=width (s G) (m G) from Nat.sub_add_cancel (powers _ _).1]
  exact seat_mass _ _ (powers _ _).2.1

theorem room:9≤mass (exp (s G) (m G)):=by
  have h:=((bounds (s G) (m G)).1)
  have e:3≤exp (s G) (m G)-2:=by omega
  unfold mass;have hi:2^3≤2^(exp (s G) (m G)-2):=Nat.pow_le_pow_right (by decide) e
  omega

theorem available (old:∀v,Fintype.card (Fiber G v)≤3) (three:∀D∈G,D.length≤3):Nonempty (Geometry G):=by
  classical
  have rows (v:Nodes G):Fintype.card {e:Position G×Bool // sideOwner G e=v}≤3:=by
    cases v with
    | inl v=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide G v)];exact old v
    | inr v=>rw [←Fintype.card_congr (PermissionUniversalAugmentedDegree.clauseSide G v),Fintype.card_fin];apply three _ (List.getElem_mem ..)
  have cols (e:Position G):Fintype.card {q:Position G×Bool // id q.1=e}≤3:=by
    let eq:{q:Position G×Bool // id q.1=e}≃Bool:={
      toFun q:=q.val.2
      invFun z:=⟨(e,z),rfl⟩
      left_inv q:=Subtype.ext (Prod.ext q.property.symm rfl)
      right_inv _:=rfl }
    rw [Fintype.card_congr eq,Fintype.card_bool];decide
  have count:Fintype.card (Position G×Bool)=m G:=by simp [m,Fintype.card_prod,mul_comm]
  obtain ⟨l,c,slots,h0,_,_,_,good,loads⟩:=PermissionUniversalMeasuredAllocation.choose (sideOwner G) id 0 0
    (s G) (m G) 3 count rows cols (room G)
  exact ⟨⟨l,c,slots,h0,good,loads⟩⟩

theorem linear:Fintype.card (Seat (k G+2) 64 (b G))≤
    (3*(2^131072+2*constant))*(Fintype.card V+G.length+2*Fintype.card (Position G)+2):=by
  rw [mass_eq];exact (prices (s G) (m G)).2.2.2

theorem source_log:Nat.clog 2 (Fintype.card (Seat (k G+2) 64 (b G))+s G-m G)=exp (s G) (m G):=by
  rw [mass_eq];apply PermissionUniversalLinearSize.source_log;unfold m;omega

#print axioms available
#print axioms linear
#print axioms source_log
end Paper7.PermissionExposedGeometry
