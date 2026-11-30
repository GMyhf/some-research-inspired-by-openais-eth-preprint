import Paper7.AlgebraPermissionReceiverPhysical

/-! The cuts are unions of symbols of the two original printed MAIN/D
layouts. Shared marks, copies and signs are returned simultaneously before
the independent sender functions or column programs are chosen. -/
namespace Paper7.ReceiverHosts
open Finset CopyCuts TwoLayouts ReceiverPhysical PhysicalCells HCPermissions
open MainAverage SourceUnions HeavyWords RouteBias DefinitionalCNF CNFCloning OrdinaryPermissions
open scoped Classical BigOperators
variable {N k K u v:ℕ} {A B:Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Nonempty (Fin K)]
  {fit:6*k≤N} {x:Port N K→Word u A} {y:Port N K→Word v B} {m:Coordinates u v→ℕ}

def Prices (z:Choice fit x y m) (root:Fin N):Prop:=
  ∀ {J R L F:Type} [Fintype J] [CommRing R] [Field L] [Field F]
    (family:J→Record (cut x y z.left z.right) L)
    (φ:R→+*L) (ψ:R→+*F) (_:Function.Injective φ)
    (out:(Port N K→Bool)→R) (_:∀a,φ (out a)=∑j,readout (family j) a),
    (((2:F)=0)→(∀a,ψ (out a)=(countCNF root a:F))→
      1≤∑j,(Fintype.card (Keys (family j)):ℚ)/2^m (family j).cut) ∧
    ((∀a,countCNF root a≤1→ψ (out a)=(countCNF root a:F))→
      1/(k+1:ℚ)≤∑j,(Fintype.card (Keys (family j)):ℚ)/2^m (family j).cut)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem chosen (z:Choice fit x y m) (root:Fin N) (large:2≤N) (width:∀q,m q≤k):Prices z root:=by
  intro J R L F _ _ _ _ family φ ψ inj out row
  exact original family (SixPorts.source fit z.labels z.copies) (fun i=>(z.copies i).2)
    m width z.margin root large φ ψ inj out row

variable (root:Fin N) (sgn:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
  (left:Position (PhysicalCells.F root sgn)→Word u A×Word u A)
  (right:(Position (PhysicalCells.F root sgn)×Bool)→Word v B×Word v B)

theorem printed (large:8≤N) (fit:6*k≤N)
    (main:∀w z,(Fintype.card A^(u+1))^2*size left (w,z)≤2*lengthSum (PhysicalCells.F root sgn))
    (appendix:∀w z,(Fintype.card B^(v+1))^2*size right (w,z)≤2*Fintype.card (Position (PhysicalCells.F root sgn)×Bool))
    (density:2*lengthSum (PhysicalCells.F root sgn)≤19*Fintype.card (Port N K))
    (manyA:22≤Fintype.card A) (manyB:43≤Fintype.card B) (m:Coordinates u v→ℕ)
    (signal:∀q,4*(m q:ℚ)≤k*(3*CommonBias.scale (width q)/1600))
    (noise:∀q,33*Fintype.card (Coordinates u v)*(k:ℚ)≤(m q:ℚ)^2) (minimum:∀q,2≤m q) (upper:∀q,m q≤k):
    ∃z:Choice fit (mainWord root sgn left) (appendixWord root sgn right) m,Prices z root:=by
  obtain ⟨z⟩:=TwoLayouts.source root sgn left right large fit main appendix density manyA manyB m signal noise minimum
  exact ⟨z,chosen z root (by omega) upper⟩

#print axioms chosen
#print axioms printed
end Paper7.ReceiverHosts
