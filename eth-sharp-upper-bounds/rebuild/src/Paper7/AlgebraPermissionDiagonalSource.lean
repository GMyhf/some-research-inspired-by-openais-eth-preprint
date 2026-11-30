import Paper7.AlgebraPermissionDiagonalOriginal
import Paper7.AlgebraPermissionUniversalLinearOriginal

/-! Both the source quadratic bound and the recovered count refer to
the measured hard core, its true padded formula, and the same nominal
word. Arbitrary ordinary files may first undergo parsimonious
occurrence cloning, including variables absent from their clauses. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionDiagonalSource
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOrder PermissionDiagonalOriginal
  PermissionDiagonalSchedule PermissionUniversalAugmentedSize
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)

theorem measurements (j:ℕ):scale (s₁ F j) (m₁ F j)=s0 F+2*old F+13*bank F j+2:=by
  have x:=PermissionDiagonalPorts.positions F (bank F j);rw [measured] at x
  change total (G F j)=old F+4*bank F j at x
  unfold scale s₁ m₁ s0;rw [x];ring

theorem square_scale (B X Y:ℕ) (h:X≤59*Y):B*X^2≤B*59^2*Y^2:=by
  calc _≤B*((59*Y)^2):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
       _=_:=by rw [Nat.mul_pow,Nat.mul_assoc]

theorem quadratic (n:ℕ) (three:∀C∈F,C.length≤3):
    mass_ F (n+1)≤3*(2^65536+128)^2*59^2*(s0 F+old F*n+2)^2:=by
  have B:=PermissionDiagonalSchedule.quadratic (s₁ F (n+1)) (m₁ F (n+1))
  rw [measurements] at B
  have c:2*bank F (n+1)≤old F*(n+1)+1:=by
    rw [show old F=total F from measured F];exact (PermissionDiagonalPorts.capacity (total F) (n+1)).2
  have h:=PermissionUniversalLinearOriginal.occurrences F three
  have e:s0 F+2*old F+13*bank F (n+1)+2≤59*(s0 F+old F*n+2):=by
    rw [Nat.mul_add,Nat.mul_one] at c;omega
  exact B.trans (square_scale _ _ _ e)

abbrev sourceWidth (j p H dt:ℕ):=p+8*H*dt+8*mass_ F j*(order_ F j+2+1)

theorem source (used:Function.Surjective (owner F)) (rank p H dt:ℕ):
    let n:=Fintype.card V
    let w:=sourceWidth F (n+1) p H dt
    PermissionUniversalPathRead.read w (n+2) (k₀ F (n+1)) (b₃ F (n+1) w) (b₅ F (n+1)) 0
      (old F) (word F (n+1) w rank)=Fintype.card {x:V→Bool //Holds F x}:=by
  classical
  exact recovers F _ _ rank (Fintype.card V) _ used rfl (PermissionUniversalFormula.limit F)
    (by omega) (precision F _ p H dt)

theorem ordinary [DecidableEq V] (rank p H dt:ℕ):
    let n:=Fintype.card V
    let G₀:=encode F
    let w:=sourceWidth G₀ (n+1) p H dt
    PermissionUniversalPathRead.read w (n+2) (k₀ G₀ (n+1)) (b₃ G₀ (n+1) w) (b₅ G₀ (n+1)) 0
      (old G₀) (word G₀ (n+1) w rank)=Fintype.card {x:V→Bool //Holds F x}:=by
  exact recovers (encode F) _ _ rank (Fintype.card V) _ (PermissionUniversalSize.positive_occ F)
    (Fintype.card_congr (solutionEquiv F)) (PermissionUniversalFormula.limit F)
    (by omega) (precision (encode F) _ p H dt)

#print axioms measurements
#print axioms quadratic
#print axioms source
#print axioms ordinary
end Paper7.PermissionDiagonalSource
