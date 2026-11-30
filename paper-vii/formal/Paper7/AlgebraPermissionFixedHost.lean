import Paper7.AlgebraPermissionFixedSeats
import Paper7.AlgebraPermissionRightPrice

/-! One ordered native geometry, address rule, precision and public
decoder for all bounded programs and instances of the prescribed
dimensions. The source is the actual partial-pin CNF; its count is
the entire free witness fiber. -/
namespace Paper7.PermissionFixedHost
open SharedCircuit DefinitionalCNF CNFCloning SourceFormula PermissionFixedInterpreter
  PermissionFixedFormula PermissionFixedSeats SourceSeats PermissionUniversalSchedule
open scoped Classical
noncomputable section
variable (a w:ℕ)
abbrev M:=mass (lam a w)
def width (p H dt:ℕ):ℕ:=p+8*H*dt+8*M a w*(exp_ a w+1)
def shift:ℕ:=M a w/128-edges a w
def response (z:Public a w→Bool) (rank p H dt:ℕ):FinitePrecision.Word (width a w p H dt):=
  PermissionUniversalWord.child (core a w z) (γ a w) (assign a w z) rank (width a w p H dt)

theorem exponent_ (z:Public a w→Bool) (p:ℕ):
    PermissionUniversalWord.power (core a w z) (γ a w) (assign a w z) p=shift a w:=by
  have l:=mesh (records a w) (edges a w)
  have span:k a w+2=exp_ a w:=Nat.sub_add_cancel l.1
  have size:Fintype.card (Seat (k a w+2) 64 (blocks a w))=M a w:=by
    rw [span];exact seat_mass _ _ l.2.2
  have h:=PermissionRightPrice.exact_ (γ a w) (assign a w z) (sideOwner (core a w z))
    (PermissionUniversalWord.old (core a w z) p) ((γ a w) 0)
  rw [if_pos rfl,size,PermissionDiagonalOrder.measured,edges_ a w z] at h;exact h

theorem original (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool) (rank t H dt:ℕ):
    PermissionUniversalDecode.read (k a w+2) (shift a w) (width a w t H dt) (response a w (pins p o x) rank t H dt)=
      (Nat.card {y:Fin w→Bool // accepted p o x y=true}:ℤ):=by
  let z:=pins p o x
  have l:=mesh (records a w) (edges a w)
  have span:k a w+2=exp_ a w:=Nat.sub_add_cancel l.1
  have size:Fintype.card (Seat (k a w+2) 64 (blocks a w))=M a w:=by rw [span];exact seat_mass _ _ l.2.2
  have positive:0<M a w:=by unfold M mass;positivity
  have fit:Fintype.card (Site a w)+1≤2^(k a w+2):=by
    rw [span];exact (Nat.add_le_add_right (Nat.le_add_right _ (clauses a w)) _).trans l.2.1
  have enough:8*M a w<width a w t H dt:=by
    unfold width;nlinarith only [positive,l.1,Nat.mul_le_mul_left (M a w) l.1]
  have ans:=PermissionUniversalWord.recovers (core a w z) (γ a w) (assign a w z) rank (used a w z)
    (size ▸ positive) fit (size ▸ enough)
  rw [exponent_ a w z,←Nat.card_eq_fintype_card,count_ a w p o x] at ans
  exact ans

#print axioms exponent_
#print axioms original
end
end Paper7.PermissionFixedHost
