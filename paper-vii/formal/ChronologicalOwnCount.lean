import CompactNativeRun
import DiagonalReceiver

/-! Alternative chronological clone: evaluate and decode its OWN scalar.
The proof uses a parsimonious map only at the recovered model count,
never to identify a chronological soft word with the frozen soft word. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalCount
open DefinitionalCNF CNFCloning
open PermissionDiagonalGeometry PermissionDiagonalOriginal
open PermissionUniversalSoft PermissionUniversalPath
open CircuitLanguages Preparation ReductionLanguages NativeDfsControl NativeDfsControl.Files
open NativeDfsActive.Direct
open scoped Classical
attribute [local instance] Classical.propDecidable

def header {V : Type} [Fintype V] (G : CNF V) (n w : Nat) (full : Bool) : Header :=
  let j := n+1
  ⟨w,n+2,k₀ G j,(if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w),
    b₅ G j,0,Fintype.card (Position G),n⟩

def value {V : Type} [Fintype V] (G : CNF V) (n w : Nat) (full : Bool) :
    FinitePrecision.Word (header G n w full).p :=
  NativeNetwork.contraction (compactWordNet G (n+1) w full)

theorem own_reader {V : Type} [Fintype V] [DecidableEq V] (G : CNF V) (n w count : Nat)
    (full : Bool) (used : Function.Surjective (owner G))
    (models : Fintype.card {x : V→Bool // Holds G x}=count) (bound : count≤2^n)
    (wide : 8*mass_ G (n+1)<w)
    (f : Input→Input) (reader : PermissionLucasPort.Reads f) :
    Fields.bits (f ((header G n w full).arg (value G n w full)))=
      BitStream.low (n+1) count [] := by
  let j := n+1
  let b := if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w
  let y := soft (PermissionUniversalSoft.formula G) (mat^(j+1))
  have paid := PermissionDiagonalOriginal.budget G j
  have pos : 0<mass_ G j := by unfold mass_ PermissionUniversalSchedule.mass;positivity
  have fit := PermissionUniversalPathHeight.fits j (k₀ G j) (mass_ G j) w (PermissionUniversalSoft.formula G)
    (PermissionUniversalFormula.boolean_rows G used) paid.1 paid.2 pos wide
  have packed : value G n w full =
      ((((PermissionUniversalPathRead.padding b (b₅ G j) 0 : Nat):Int) * ((2:Int)^(k₀ G j)*y)):Int) := by
    change NativeNetwork.contraction (compactWordNet G j w full) = _
    rw [compactWordNet_value, weightedNetwork_value]
    change ((padScale G j w full*y:Int):FinitePrecision.Word w)=_
    simp only [padScale,b,mul_assoc]
  have run := reader w (n+2) (k₀ G j) b (b₅ G j) 0 (Fintype.card (Position G)) n
    (value G n w full) y (lt_of_le_of_lt (Nat.zero_le _) wide) le_rfl fit packed
  exact run.trans (congrArg (fun z:Nat=>BitStream.low (n+1) z [])
    (chronological_count G n w count full used models bound wide))

theorem counted_own_machine {A : Type} (h : A→Problem) (V : A→Type) [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (G : (i : A)→CNF (V i)) (n count T W : A→Nat)
    (full : Bool) (raw : A→List Bool) (LD : Decider) (lo : Fin LD.k)
    (front : Prints raw (fun i=>pair (h i).source (header (G i) (n i) (h i).g.p full).bytes))
    (valid : ∀i,(h i).valid LD lo (T i) (W i)) (ell : ∀i,(h i).g.ell=1)
    (rows : ∀i,OrderedRows (h i) (compactWordNet (G i) (n i+1) (h i).g.p full))
    (used : ∀i,Function.Surjective (owner (G i)))
    (models : ∀i,Fintype.card {x : V i→Bool // Holds (G i) x}=count i)
    (bound : ∀i,count i≤2^(n i)) (width : ∀i,8*mass_ (G i) (n i+1)<(h i).g.p) :
    ∃ Z : Decider, ∃o : Fin Z.k, ∃C e U u B b : Nat, ∀i,
      let hdr := header (G i) (n i) (h i).g.p full
      let P := U*((raw i).length+1)^u
      let Q := B*((pair (h i).source hdr.bytes).length+(h i).g.p+1)^b
      let S := C*((h i).source.length+1)^e
      ∃t≤P+1+Q+(2^(h i).g.E+1)*(S+784*((h i).g.V+(h i).g.H+1)*T i),
        FileCall.Returns Z o (Fields.word (raw i))
          (Fields.word (BitStream.low (n i+1) (count i) [])) t (max P (Q+(S+256*W i))) := by
  obtain ⟨D,d,C,e,eval⟩ := charged_ordered_value LD lo
  let a := fun i=>header (G i) (n i) (h i).g.p full
  let x := fun i=>value (G i) (n i) (h i).g.p full
  let out := fun i=>BitStream.low (n i+1) (count i) []
  obtain ⟨Z,o,U,u,B,b,run_⟩ := from_joint_frontend raw (fun i=>(h i).source) out a x front D d
  refine ⟨Z,o,C,e,U,u,B,b,?_⟩
  intro i
  obtain ⟨t,ht,reply_⟩ := eval (h i) (T i) (W i) (valid i) (ell i) _ (rows i)
  obtain ⟨r,hr,done_⟩ := run_ i t _ reply_
    (fun f reader=>own_reader (G i) (n i) (h i).g.p (count i) full (used i) (models i) (bound i) (width i) f reader)
  have len : (NativeBinary.encode (a i).p (x i)).length=(h i).g.p := NativeBinary.encode_length _
  simp only [len] at hr done_
  exact ⟨r,hr.trans (Nat.add_le_add_left ht _),done_⟩

#print axioms own_reader
#print axioms counted_own_machine
end Paper7.DiagonalCompose.ChronologicalCount
