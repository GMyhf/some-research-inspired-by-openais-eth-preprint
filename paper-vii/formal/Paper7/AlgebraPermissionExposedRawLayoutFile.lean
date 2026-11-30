import Paper7.AlgebraPermissionExposedRawRows
import Paper7.AlgebraPermissionExposedAllocationBudget
import Paper7.RawFamilyRAMFile

/-! The original signed compact CNF is the only data payload. Taking
the actual two public dimensions of its linear nonreflected schedule
gives every edge's two row labels, selected column and load thresholds
in one fixed, polynomial-time ordinary returned file. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionExposedRawLayoutFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedFirstFit PermissionExposedGeometry
  PermissionExposedBucketEndpoint PermissionExposedRawRows PermissionExposedPackingBits PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Classical Matrix

def source {n:ℕ} (F:CNF (Fin n)) (q r:ℕ):Input:=
  RawFamily.binarySource (by decide:6≤252) (dim F q r) (PermissionIndexedFile.write F)
def bins_ {n:ℕ} (F:CNF (Fin n)):=labels (k F)
def slots_ {n:ℕ} (F:CNF (Fin n)):=reserveCount (k F) (b F)
instance {n:ℕ} (F:CNF (Fin n)):NeZero (bins_ F):=inferInstanceAs (NeZero (64^k F))

theorem room_ {n:ℕ} (F:CNF (Fin n)):2≤slots_ F:=by
  have hi:12≤slots_ F:=(PermissionExposedAllocationBudget.positive (s F) (m F)).2;omega
theorem fits_ {n:ℕ} (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀C∈F,C.length≤3):
    ∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c:=by
  let q:=bins_ F;let R:=slots_ F;let A:=3*(s F/q+1);let es:=endpoint (q:=q) F
  have room:A+A<(R-1)*q:=PermissionExposedGreedyGeometry.room_ F
  have all_ (r:Fin q):mass es (total F) r≤A:=
    sparse (PermissionExposedGreedyGeometry.sourceOwner F (ids n)) 3 (PermissionExposedGreedyGeometry.degree F (ids n) small three) r
  intro i hi;exact ⟨color R es i,fits_color R A es i room (fun r=>((monotone_mass es r) hi.le).trans (all_ r))⟩

theorem size {n:ℕ} (F:CNF (Fin n)) (q r:ℕ):
    (source F q r).1=(width n F.length+F.length+2*(PermissionIndexedFile.write F).length+n+q+r+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dim];ring

theorem charged {n:ℕ} (F:CNF (Fin n)):
    bins_ F+slots_ F≤2*(3*(2^131072+2*PermissionUniversalLinearSize.constant))*(s F+m F+2):=by
  let q:=bins_ F;let R:=slots_ F
  have qp:0<q:=(PermissionExposedAllocationBudget.positive (s F) (m F)).1
  have rp:0<R:=(by have:=room_ F;change 0<slots_ F;omega)
  have units:R*q^2*(4*64^4)=PermissionUniversalSchedule.mass (PermissionUniversalLinearSize.exp (s F) (m F)):=PermissionExposedAllocationBudget.identity _ _
  have bound: R*q^2*(4*64^4)≤(3*(2^131072+2*PermissionUniversalLinearSize.constant))*(s F+m F+2):=
    units.le.trans (PermissionUniversalLinearSize.prices (s F) (m F)).2.2.2
  have qq:q≤q^2:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=q) qp (show 1≤2 by decide)
  have qr:q^2≤R*q^2:=Nat.le_mul_of_pos_left _ rp
  have rr:R≤R*q^2:=Nat.le_mul_of_pos_right _ (pow_pos qp _)
  have full:R*q^2≤R*q^2*(4*64^4):=Nat.le_mul_of_pos_right _ (by decide)
  have a:=qq.trans (qr.trans (full.trans bound));have b:=rr.trans (full.trans bound)
  change q+R≤_;rw [Nat.mul_assoc 2 _ _]
  rw [two_mul];exact Nat.add_le_add a b

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀x,Fintype.card (Fiber F x)≤3)→(∀c∈F,c.length≤3)→
      let q:=bins_ F;let r:=slots_ F;let base:=start F q r;let K:=total F;let es:=endpoint (q:=bins_ F) F
      let src:=source F q r;let mem:=RawFamily.ram src (f src)
      (∀i<K,∀s<q+2,∀c:Fin q,∀t<r,mem (base+place (2*K*q) q r i s c.val t)=values r es i s c.val t) ∧
        (∀i<K,∀c:Fin q,∀a:Bool,mem (base+data 0 q i a.toNat c.val)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  obtain ⟨D,out,f,C,e,print_,run⟩:=RawFamily.all_files program (by decide)
  refine ⟨D,out,f,C,e,print_,?_⟩;intro n F small three
  let q:=bins_ F;let r:=slots_ F;let v:=dim F q r;let xs:=PermissionIndexedFile.write F
  have actual:=from_file (q:=q) F three r (room_ F) (fits_ F small three)
  constructor
  · intro i hi h hh c t ht;exact (run v xs _).trans (actual.1 i hi h hh c t ht)
  · intro i hi c a;exact (run v xs _).trans (actual.2 i hi c a)

#print axioms charged
#print axioms ordinary
end Paper7.PermissionExposedRawLayoutFile
