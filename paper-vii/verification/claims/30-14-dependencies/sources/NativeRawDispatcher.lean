import NativeMeasuredSchedule
import NativeRowSelector

/-! Ordinary dispatcher with no field-observer premises: all values
are obtained from the original signed word or the actual star envelope.
The typed constraints assert legal input-file geometry only. -/
noncomputable section
namespace Paper7.DiagonalCompose.RawDispatcher
open NativeDfsControl.Files NativeValueOracle.CNFPad WordClass.Physical
open CP131.DiagonalRaw

def request {A : Type} (j : A→MeasuredSchedule.SourceJob) (cert ports : A→List Bool)
    (w v : A→Nat) (a : A) : List Bool :=
  LocalDescriptor.request (raw (j a).1) (cert a)
    (CircuitEncoding.Code.field (w a) (v a)) (ports a)

def answer {A : Type} (j : A→MeasuredSchedule.SourceJob) (ports : A→List Bool)
    (v : A→Nat) (p H dt : Nat) (full : Bool) (a : A) : List Bool :=
  let t := actual (j a).1.F p H dt full
  let J := (j a).1
  NativeBinary.encode t.width (Dispatch.coefficient t.width t.d t.twos t.threes t.fives
    (RowSelector.right J (v a)) (RowSelector.activity J (v a))
    (ports a) (RowSelector.signList J (v a)))

theorem ordinary {A : Type} (j : A→MeasuredSchedule.SourceJob) (cert ports : A→List Bool)
    (w v : A→Nat) (p H dt : Nat) (full : Bool)
    (fits : ∀a,v a<2^w a)
    (cap : ∀a,v a≤8*(raw (j a).1).length) :
    Prints (request j cert ports w v) (answer j ports v p H dt full) := by
  let label := fun a=>CircuitEncoding.Code.field (w a) (v a)
  let src := request j cert ports w v
  let out := fun a=>actual (j a).1.F p H dt full
  let J := fun a=>(j a).1
  have sep := LocalDescriptor.physical_separation (fun a=>raw (J a)) cert label ports
  have rawFile : Prints src (fun a=>raw (J a)) := sep.first
  have nameFile : Prints src label := sep.second.second.first
  have spinFile : Prints src ports := sep.second.second.second
  have ⟨side,tag,origTag⟩ := RowSelector.from_named_bytes J cert ports w v
    (fun a=>(j a).property) fits cap
  have signs := RowSelector.signs_from src J w v rawFile nameFile origTag
    (fun a=>(j a).property) fits
  obtain ⟨width,degree,twos,threes,fives⟩:=MeasuredSchedule.fields p H dt full
  exact Dispatch.print src (fun a=>(out a).width) (fun a=>(out a).d)
    (fun a=>(out a).twos) (fun a=>(out a).threes) (fun a=>(out a).fives)
    (fun a=>RowSelector.right (J a) (v a)) (fun a=>RowSelector.activity (J a) (v a))
    ports (fun a=>RowSelector.signList (J a) (v a))
    (rawFile.then_ (width.reindex j))
    (fun a=>MeasuredSchedule.width_lower (J a).F p H dt full)
    (rawFile.then_ (degree.reindex j))
    (rawFile.then_ (twos.reindex j)) (rawFile.then_ (threes.reindex j))
    (rawFile.then_ (fives.reindex j)) side tag spinFile signs

#print axioms ordinary
end Paper7.DiagonalCompose.RawDispatcher

namespace Paper7.DiagonalCompose.RawDispatcher
open NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle.CNFPad
open NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation

theorem vertex_fit (h : Problem) (v : Fin (h.g.V+h.g.H)) : v.val<2^h.g.width := by
  have hm : v.val<h.g.V+h.g.H := v.isLt
  have hc : h.g.V+h.g.H≤charge (h.g.V+h.g.H) h.g.E := by unfold charge;omega
  exact (hm.trans_le hc).trans (by
    unfold NativeDfsActive.OriginalGraph.width originWidth
    exact (Nat.lt_succ_self _).trans Nat.lt_two_pow_self)

theorem vertex_cap (a : MeasuredSchedule.SourceJob) (v : Nat)
    (fit : v<RowSelector.leftSize a.1+1+
         (PermissionDiagonalOrder.total a.1.F+2*RowSelector.copies a.1)) :
    v≤8*(raw a.1).length := by
  have n := a.property
  let h := PermissionDiagonalOrder.total a.1.F
  have rawLength := PermissionIndexedFile.length a.1.F
  change (raw a.1).length=3*a.1.b+1+a.1.m+h*(a.1.b+2) at rawLength
  have h2 : 2*h≤h*(a.1.b+2) := by
    rw [Nat.mul_comm 2 h]
    exact Nat.mul_le_mul_left _ (by omega)
  change v<(a.1.n+h)+(a.1.m+(a.1.n+h))+1+(h+2*(a.1.n+h)) at fit
  omega

/-- Pointwise binding to the real direct evaluator's whole finite star
type. The signs/spins are not supplied separately: spins are exactly
Query.mk ports and signs are obtained from the canonical embedded raw. -/
theorem actual_stars {A : Type} (h : A→Problem) (j : A→MeasuredSchedule.SourceJob)
    (cert : A→List Bool) (p H dt : Nat) (full : Bool)
    (desc : ∀a,(h a).g.descriptor=pair (raw (j a).1) (cert a))
    (left : ∀a,(h a).g.V=RowSelector.leftSize (j a).1)
    (right : ∀a,(h a).g.H=1+(
      PermissionDiagonalOrder.total (j a).1.F+2*RowSelector.copies (j a).1)) :
    let jj := fun z : Dispatch.StarAt h=>j z.1
    let bits := fun z : Dispatch.StarAt h=>(NativeDfsLeaf.OwnerFile.Query.mk (h z.1).geom z.2.1 z.2.2).ports
    Prints (fun z : Dispatch.StarAt h=>Dispatch.request (h z.1) z.2)
      (answer jj bits (fun z=>z.2.2.val) p H dt full) := by
  let J := fun z : Dispatch.StarAt h=>j z.1
  let C := fun z : Dispatch.StarAt h=>cert z.1
  let spins := fun z : Dispatch.StarAt h=>(NativeDfsLeaf.OwnerFile.Query.mk (h z.1).geom z.2.1 z.2.2).ports
  let w := fun z : Dispatch.StarAt h=>(h z.1).g.width
  let v := fun z : Dispatch.StarAt h=>z.2.2.val
  have limit (z : Dispatch.StarAt h) : v z≤8*(raw (J z).1).length := by
    apply vertex_cap (J z) (v z)
    calc v z < (h z.1).g.V+(h z.1).g.H := z.2.2.isLt
         _ = _ := by rw [left z.1,right z.1];simp [J,Nat.add_assoc]
  have all_ := ordinary J C spins w v p H dt full
    (fun z=>vertex_fit (h z.1) z.2.2) limit
  have in_ : (fun z : Dispatch.StarAt h=>Dispatch.request (h z.1) z.2)=request J C spins w v := by
    funext z
    unfold Dispatch.request Problem.ask request LocalDescriptor.request
    rw [desc z.1]
  rw [in_]
  exact all_

#print axioms vertex_fit
#print axioms vertex_cap
#print axioms actual_stars
end Paper7.DiagonalCompose.RawDispatcher
