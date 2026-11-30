import Paper7.AlgebraPermissionRightHostFile
import Paper7.AlgebraPermissionRightReindex
import Paper7.AlgebraPermissionRightOriginal

/-! Read the right endpoint of exactly the chronological address
assignment printed by the bare signed-CNF generator. -/
namespace Paper7.PermissionRightIndexedReading
open DefinitionalCNF CNFCloning SourceSeats PermissionUniversalSeats PermissionUniversalSchedule
open PermissionRightBareGeometry PermissionRightPageNumber PermissionRightBareParameters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
noncomputable section
variable {n:ℕ} (F:CNF (Fin n))
def order:Position F≃Fin (occ F):=(PermissionDiagonalOrder.numbering F).trans (finCongr (PermissionDiagonalOrder.measured F).symm)
def assign:Position F×Bool↪Copies (b F):=PermissionRightReindex.copies (order F) (space F)
def exponent:=lengthExp (n+F.length) (occ F)
def precision (p H dt:ℕ):=p+8*H*dt+8*M F*(exponent F+1)
def shift (full:Bool):=if full then M F/2-occ F else M F/128-occ F
def value (full:Bool) (rank p H dt:ℕ):FinitePrecision.Word (precision F p H dt):=
  PermissionRightWhole.value F (zero_ (k F)) (assign F) _ full rank
theorem numbered (z:Wires (zero_ (k F)) (assign F)):
    PermissionRightDensePorts.location (k:=k F) (space F) (PermissionRightReindex.order (order F) (space F) z).val=
      PermissionBareSegmentAddress.addr (positions (zero_ (k F)) (assign F) z):=PermissionRightReindex.actual (order F) (space F) z
theorem mesh_:(k F+2)=exponent F:=Nat.sub_add_cancel (mesh (n+F.length) (occ F)).1
theorem mass_:Fintype.card (Seat (k F+2) 64 (b F))=M F:=by
  rw [mesh_];exact seat_mass _ _ (mesh (n+F.length) (occ F)).2.2
theorem original (f:Input→Input) (reads:PermissionRightOriginal.Reads f)
    (used:Function.Surjective (owner F)) (full:Bool) (rank p H dt countBits:ℕ) (outfit:countBits≤n):
    let Q:=precision F p H dt;let z:=value F full rank p H dt
    Fields.bits (f (PermissionRightFile.input (exponent F) Q (shift F full) countBits z))=
      BitStream.low (countBits+1) (Nat.card {x//Holds F x}) []:=by
  let h:=occ F;let a:=exponent F;let Q:=precision F p H dt
  have mesh:=PermissionUniversalSchedule.mesh (n+F.length) h
  have pos:0<M F:=by unfold M mass;positivity
  have high:8*M F<Q:=by dsimp [Q,precision];have pos_:2≤exponent F:=mesh.1;nlinarith only [pos,pos_,Nat.mul_le_mul_left (M F) pos_]
  have fit:n+1≤2^a:=(Nat.add_le_add_right (Nat.le_add_right n F.length) 1).trans mesh.2.1
  have rt:=PermissionRightWhole.reading F (zero_ (k F)) (assign F) Q full rank used
    ((mass_ F).symm ▸ pos) ((mass_ F).symm ▸ high) (by rw [Fintype.card_fin,mesh_];exact fit)
  change PermissionRightWhole.shift F (k:=k F) (b:=b F) full <Q ∧ _ at rt
  have k_:PermissionRightWhole.shift F (k:=k F) (b:=b F) full=shift F full:=by unfold PermissionRightWhole.shift shift;rw [mass_];rfl
  rw [k_,mesh_] at rt
  have small:countBits+1≤PermissionUniversalPostprocess.wordBits (exponent F)+1:=by unfold PermissionUniversalPostprocess.wordBits;change countBits+1≤2*2^a+1+1;omega
  dsimp only
  apply (reads (exponent F) Q (shift F full) countBits (value F full rank p H dt) rt.1 rt.2.1 small).trans
  rw [show PermissionUniversalDecode.read (exponent F) (shift F full) Q (value F full rank p H dt)=_ from rt.2.2,Int.toNat_natCast,Nat.card_eq_fintype_card]
theorem fee (full:Bool) (rank p H dt countBits:ℕ):
    (PermissionRightFile.input (exponent F) (precision F p H dt) (shift F full) countBits (value F full rank p H dt)).1=
      (2^exponent F+2*precision F p H dt+shift F full+countBits+1)*8:=PermissionRightFile.size ..
#print axioms numbered
#print axioms original
end
end Paper7.PermissionRightIndexedReading

