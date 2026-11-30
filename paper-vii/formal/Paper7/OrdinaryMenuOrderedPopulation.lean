import Paper7.OrdinaryMenuOrderedMass
import Paper7.OrdinaryMenuPermissionCloneChart
import Paper7.OrdinaryMenuCoreMass
import Paper7.AlgebraPermissionFileBounds

/-! Leading occupancy and vertex bounds for the exact signed chronological
Hamiltonian CNF. The model equivalence is used only to transport a
cardinality and to exhibit a satisfying member of the fixed shape. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedPopulation
open DefinitionalCNF CNFCloning CopyCuts HCSwitch HCPermissions OrdinaryPermissions PhysicalCells
open GlobalParityCompleteHost GlobalParitySignedModels
open scoped Classical

theorem cost {N k : ℕ} (r : Fin N) (t : ℕ) (large : 2≤N)
    (enough : t*(180000*(Nat.clog 2 N+1)+18)≤k) :
    t*(6*lengthSum (HamiltonianPorts.formula (loopless N) r)+18*PhysicalCells.M (N:=N))≤PhysicalCells.P (N:=N) (K:=k) := by
  let E:=N*(N-1)
  have rel:(N+1)^2≤10*E:=by
    have e:N-1+1=N:=by omega
    have f:N-2+2=N:=by omega
    have z:=Nat.zero_le ((N-1)*(N-2))
    unfold E;nlinarith only [e,f,z,large,sq_nonneg (N-2:ℤ)]
  have h:=PhysicalCells.base_cost r
  have degree:=Nat.mul_le_mul_right (Nat.clog 2 N+1) rel
  have raw:6*lengthSum (HamiltonianPorts.formula (loopless N) r)+18*E≤E*(180000*(Nat.clog 2 N+1)+18):=by nlinarith only [h,degree]
  rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension]
  exact (Nat.mul_le_mul_left t raw).trans (by simpa only [E,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left E enough)

theorem combine {t B H M P : ℕ} (mass : H≤6*B+18*(M+P)) (cost : t*(6*B+18*M)≤P) :
    t*H≤(18*t+1)*P := by nlinarith only [Nat.mul_le_mul_left t mass,cost]

attribute [local irreducible] form HamiltonianPorts.formula in
theorem density (d k : ℕ) (spin : Pin (PermanentEncoding.Edge (loopless (d+1))) k→Bool)
    (t : ℕ) (large : 2≤d+1) (enough : t*(180000*(Nat.clog 2 (d+1)+1)+18)≤k) :
    t*(2*lengthSum (form d (w d) k spin))≤(18*t+1)*PhysicalCells.P (N:=d+1) (K:=k) :=
  combine (OrderedMass.physical d k spin) (cost (0:Fin (d+1)) t large enough)

attribute [local irreducible] form in
theorem leading (d t : ℕ) (spin : Pin (PermanentEncoding.Edge (loopless (d+1))) (printedK (d+1))→Bool)
    (large : 2≤d+1) (lim : 1000000*(t+1)≤Nat.clog 2 (d+1)) :
    t*(2*lengthSum (form d (w d) (printedK (d+1)) spin))≤(18*t+1)*PhysicalCells.P (N:=d+1) (K:=printedK (d+1)) :=
  density d _ spin t large (OrdinaryMenuCore.scaled_copies t lim)

theorem shape {n m : ℕ} (F : CNF (Fin n)) (G : CNF (Fin m))
    (same : incidences (rename Fin.val F)=incidences (rename Fin.val G)) :
    F.length=G.length ∧ lengthSum F=lengthSum G := by
  have rows:=PermissionCloneChart.sizes_eq same
  have size := congrArg List.length rows
  have mass := congrArg List.sum rows
  constructor
  · simpa only [List.length_map,rename] using size
  · simpa only [lengthSum,rename,List.map_map,Function.comp_def,List.length_map] using mass

theorem declarations {n : ℕ} (F : CNF (Fin n)) (used : Function.Surjective (owner F)) : n≤lengthSum F := by
  have cap:=Fintype.card_le_of_surjective (owner F) used
  simpa only [Fintype.card_fin,PhysicalCells.positions] using cap

def positiveSigns (d k : ℕ) (x : CopyCuts.Port (d+1) k→Bool) := bits (fun _=>true) (fun e j=>x (e,j))

def value (d k : ℕ) (x : CopyCuts.Port (d+1) k→Bool) :=
  Fintype.card (model (form d (w d) k (positiveSigns d k x)))

attribute [local irreducible] form HCPermissions.immutable in
theorem count (d k : ℕ) (x : CopyCuts.Port (d+1) k→Bool) : value d k x=countCNF (0:Fin (d+1)) x :=
  Fintype.card_congr (GlobalParitySignedModels.models d k (fun _=>true) (fun e j=>x (e,j)))

attribute [local irreducible] form HCPermissions.immutable in
theorem some_model (d k : ℕ) (large : 2≤d+1) (positive : 0<k) :
    ∃s : Pin (PermanentEncoding.Edge (loopless (d+1))) k→Bool,Nonempty (model (form d (w d) k s)) := by
  let p:=TourSampling.sampled (1:TourSampling.Order d)
  let rep (_ : CopyCuts.Edge (d+1)) : Fin k := ⟨0,positive⟩
  let z := fun (e : CopyCuts.Edge (d+1)) (i : Fin k)=>if i=rep e then TourSampling.available p e else true
  let s := bits (fun _=>true) z
  have one:Fintype.card (model (immutable (loopless (d+1)) 0 s))=1:=TourSampling.has_one (0:Fin (d+1)) large rep p
  have actual:Fintype.card (model (form d (w d) k s))=1 :=
    (Fintype.card_congr (GlobalParitySignedModels.models d k (fun _=>true) z)).trans one
  exact ⟨s,Fintype.card_pos_iff.mp (by rw [actual];decide)⟩

attribute [local irreducible] form in
theorem vertices (d k : ℕ) (s : Pin (PermanentEncoding.Edge (loopless (d+1))) k→Bool)
    (large : 2≤d+1) (positive : 0<k) :
    let F:=form d (w d) k s
    PermissionDiagonalOrder.total (base d (w d) k s)+F.length≤2*lengthSum F := by
  obtain ⟨v,⟨good⟩⟩:=some_model d k large positive
  have eq:=shape _ _ (PermissionCloneChart.literal d (w d) k s v).2
  have rows:=PermissionFileBounds.clauseCount _ good
  have decs:=declarations _ (GlobalParityHostBounds.formed d k s).2.2.1
  exact Nat.add_le_add decs (eq.1.le.trans (rows.trans_eq eq.2.symm)) |>.trans_eq (two_mul _).symm

end Paper7.OrdinaryMenuPublic.OrderedPopulation
#print axioms Paper7.OrdinaryMenuPublic.OrderedPopulation.count
#print axioms Paper7.OrdinaryMenuPublic.OrderedPopulation.vertices
#print axioms Paper7.OrdinaryMenuPublic.OrderedPopulation.leading
