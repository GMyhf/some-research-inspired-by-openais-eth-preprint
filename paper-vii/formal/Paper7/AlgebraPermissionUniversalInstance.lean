import Paper7.AlgebraPermissionUniversalWord

/-! One right-endpoint array and query word for every explicit input
CNF, with the original source scale and bounded-occurrence ordinary
preprocessing. Every size parameter and capacity follows from the
input data. -/
namespace Paper7.PermissionUniversalInstance
open Finset SourceSeats DefinitionalCNF CNFCloning PermissionUniversalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)

noncomputable abbrev rows:=encode F
noncomputable abbrev records:=Fintype.card (Clone F)+(rows F).length
noncomputable abbrev edges:=Fintype.card (Position (rows F))
noncomputable abbrev lam:=lambda (records F) (edges F)
noncomputable abbrev a:=lengthExp (records F) (edges F)
noncomputable abbrev offset:=a F-2
noncomputable abbrev blocks:=PermissionUniversalSchedule.copies (lam F) (a F)
noncomputable abbrev M:=mass (lam F)

omit [DecidableEq V] in
theorem span:offset F+2=a F:=Nat.sub_add_cancel (mesh (records F) (edges F)).1

noncomputable def assign:Position (rows F)×Bool↪Copies (blocks F):=
  PermissionUniversalSize.allocate (room (records F) (edges F))

noncomputable def label:Word (offset F+2) 64:=fun _=>0

omit [DecidableEq V] in
theorem size:Fintype.card (Seat (offset F+2) 64 (blocks F))=M F:=by
  rw [span];exact seat_mass (lam F) (a F) (mesh (records F) (edges F)).2.2

noncomputable def width (p h dt:ℕ):ℕ:=p+8*h*dt+8*M F*(a F+1)
noncomputable def scalar (n p h dt:ℕ):FinitePrecision.Word (width F p h dt):=
  PermissionUniversalWord.child (rows F) (label F) (assign F) n (width F p h dt)

theorem recovered (n p h dt:ℕ):
    PermissionUniversalDecode.read (offset F+2)
      (PermissionUniversalWord.power (rows F) (label F) (assign F) (width F p h dt)) (width F p h dt)
      (scalar F n p h dt)=(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  have m:0<M F:=by dsimp [M,mass];positivity
  have l:=mesh (records F) (edges F)
  have pr:8*M F<width F p h dt:=by dsimp [width];nlinarith only [m,l.1,Nat.mul_le_mul_left (M F) l.1]
  have fitcl:Fintype.card (Clone F)+1≤2^(a F):=(Nat.add_le_add_right (Nat.le_add_right (Fintype.card (Clone F)) (rows F).length) 1).trans l.2.1
  unfold scalar
  rw [PermissionUniversalWord.recovers (rows F) (label F) (assign F) n (PermissionUniversalSize.positive_occ F)
    (by rw [size];exact m) (by rw [span];exact fitcl) (by rw [size];exact pr)]
  exact congrArg (fun j:ℕ=>(j:ℤ)) (Fintype.card_congr (solutionEquiv F))

theorem printed (three:∀C∈F,C.length≤3):
    (∀C∈rows F,C.length≤3) ∧ (∀v,occurrences (rows F) v≤3) ∧
    Nat.clog 2 (padded (lam F) (records F) (edges F))=lam F ∧
    M F≤(128*input (records F) (edges F))^131072:=by
  obtain ⟨lo,_,_,hi⟩:=PermissionUniversalSchedule.original (records F) (edges F)
  exact ⟨encode_width F three,occurrence_three F,lo,hi⟩

#print axioms size
#print axioms recovered
#print axioms printed
end Paper7.PermissionUniversalInstance
