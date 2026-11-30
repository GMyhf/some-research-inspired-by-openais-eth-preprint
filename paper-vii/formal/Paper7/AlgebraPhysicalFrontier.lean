import Paper7.AlgebraCoordinateMass
import Paper7.AlgebraGroupTerms

/-! One theorem for the two physical routes on the very same CNF.
D uses the printed group-port padding at each actual packing; MAIN
uses the ordered full incidence cells of the original clauses. -/

namespace Paper7.PhysicalFrontier
open Finset CopyCuts HeavyWords SourceUnions CoordinateMass NativeNetwork
open OrdinaryPermissions HCPermissions DefinitionalCNF CNFCloning
open scoped Classical BigOperators
variable {N K u d:ℕ} {A R F L T:Type} [Fintype A] [Nonempty A] [DecidableEq A]
  [CommRing R] [Field F] [Field L] [Fintype T] [Nonempty (Fin K)]
abbrev Routes (u d:ℕ):=Fin (u+1)⊕Fin d
def Symbol (A:Type) {u d:ℕ}:Routes u d→Type:=Sum.elim (fun _=>A) (fun _=>Fin 64)

instance labels {q:Routes u d}:Fintype (Symbol A q):=by cases q <;> dsimp [Symbol] <;> infer_instance
instance eqLabels {q:Routes u d}:DecidableEq (Symbol A q):=by cases q <;> dsimp [Symbol] <;> infer_instance

variable (root:Fin N) (s:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
  (cell:Position (PhysicalCells.F root s)→Word u A×Word u A)
  (a B t:Fin d→ℕ) (P:∀j,Packing (net (R:=R) root s) (a j) (B j))
  (O:∀j,Ownership (P j) (t j) 64) (pad:∀j,Padding (P j) (O j))

noncomputable def owner (q:Routes u d) (p:Port N K):Symbol A q:=match q with
  | .inl i=>(cell (PhysicalCells.inPos root s p)).1 i
  | .inr j=>(O j).rg ((net root s).left (PhysicalCells.inWire root s p))

include pad in
omit [Nonempty (Fin K)] in
theorem real_mass (printed:∀w z,(Fintype.card A^(u+1))^2*size cell (w,z)≤2*lengthSum (PhysicalCells.F root s))
    (density:2*lengthSum (PhysicalCells.F root s)≤19*Fintype.card (Port N K)) (many:22≤Fintype.card A)
    (q:Routes u d) (g:Symbol A q):
    10*size (owner root s cell a B t P O q) g≤9*Fintype.card (Port N K):=by
  cases q with
  | inl i=>
    exact main_threshold many (main_group root s cell printed i g) density
  | inr j=>
    exact d_threshold (appendix_group root s (P j) (O j) (pad j) g) density

include pad in
theorem original (printed:∀w z,(Fintype.card A^(u+1))^2*size cell (w,z)≤2*lengthSum (PhysicalCells.F root s))
    (density:2*lengthSum (PhysicalCells.F root s)≤19*Fintype.card (Port N K)) (many:22≤Fintype.card A)
    (copyRoom:100*((u+1)+d)≤N*(N-1)) (k h:ℕ) (blocks:1000*(4*k+2)≤N)
    (width:2*h*((u+1)+d)+Nat.clog 2 ((u+1)+d)≤k/16384) (rounding:((u+1)+d)*k≤h^2)
    (φ:R→+*F) (ψ:R→+*L) (inj:Function.Injective φ) (two:(2:L)=0)
    (W:(Port N K→Bool)→R) (parity:∀x,ψ (W x)=(countCNF root x:L))
    (terms:T→GroupTerms.Local (Symbol A) (owner root s cell a B t P O) F)
    (sum:∀x,φ (W x)=∑j,GroupTerms.value _ _ (terms j) x):2^h≤Fintype.card T:=by
  have nh:0<Fintype.card (Port N K):=by
    change 0<PhysicalCells.P (N:=N) (K:=K)
    rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension]
    have kp:0<K:=Fin.pos_iff_nonempty.mpr inferInstance
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) kp
  have sizeR:Fintype.card (Routes u d)=(u+1)+d:=by simp [Routes]
  exact GroupTerms.frontier _ _ root (Fintype.card_pos_iff.mp nh) (real_mass root s cell a B t P O pad printed density many)
    (by simpa only [sizeR] using copyRoom) k h blocks (by simpa only [sizeR] using width) (by simpa only [sizeR] using rounding)
    φ ψ inj two W parity terms sum

#print axioms real_mass
#print axioms original
end Paper7.PhysicalFrontier
