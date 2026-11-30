import Paper7.AlgebraPhysicalFrontier
import Paper7.AlgebraSourceFourGroups

/-! The original complete four-block random restriction on the simultaneous
physical MAIN and Appendix D routes, with an explicit N/log N margin. -/

namespace Paper7.SourceFourPhysical
open Finset CopyCuts HeavyWords SourceUnions CoordinateMass NativeNetwork
open OrdinaryPermissions HCPermissions DefinitionalCNF CNFCloning
open scoped Classical BigOperators
variable {N K u d:ℕ} {A R F L T:Type} [Fintype A] [Nonempty A] [DecidableEq A]
  [CommRing R] [Field F] [Field L] [Fintype T] [Nonempty (Fin K)]
open PhysicalFrontier

variable (root:Fin N) (s:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
  (cell:Position (PhysicalCells.F root s)→Word u A×Word u A)
  (a B t:Fin d→ℕ) (P:∀j,Packing (net (R:=R) root s) (a j) (B j))
  (O:∀j,Ownership (P j) (t j) 64) (pad:∀j,Padding (P j) (O j))

include pad in
theorem original (printed:∀w z,(Fintype.card A^(u+1))^2*size cell (w,z)≤2*lengthSum (PhysicalCells.F root s))
    (density:2*lengthSum (PhysicalCells.F root s)≤19*Fintype.card (Port N K)) (many:22≤Fintype.card A)
    (funds:16000000*((u+1)+d)^3≤N)
    (φ:R→+*F) (ψ:R→+*L) (inj:Function.Injective φ) (two:(2:L)=0)
    (W:(Port N K→Bool)→R) (parity:∀x,ψ (W x)=(countCNF root x:L))
    (terms:T→GroupTerms.Local (Symbol A) (owner root s cell a B t P O) F)
    (sum:∀x,φ (W x)=∑j,GroupTerms.value _ _ (terms j) x):2^(SourceFourSchedule.margin N ((u+1)+d))≤Fintype.card T:=by
  have large:320≤N:=(SourceFourSchedule.ready (by omega : 0<(u+1)+d) funds).1
  have nh:0<Fintype.card (Port N K):=by
    change 0<PhysicalCells.P (N:=N) (K:=K)
    rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension]
    have kp:0<K:=Fin.pos_iff_nonempty.mpr inferInstance
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) kp
  have sizeR:Fintype.card (Routes u d)=(u+1)+d:=by simp [Routes]
  simpa only [sizeR] using SourceFourGroups.original _ _ root (Fintype.card_pos_iff.mp nh) (real_mass root s cell a B t P O pad printed density many)
    (by simpa only [sizeR] using funds)
    φ ψ inj two W parity terms sum


#print axioms original
end Paper7.SourceFourPhysical
