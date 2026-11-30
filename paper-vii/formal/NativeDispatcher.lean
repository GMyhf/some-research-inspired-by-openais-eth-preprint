import NativeCoefficientWords
import NativeDescriptor
import Paper7.NativeDfsFileCallback
import Paper7.NativeDfsOriginArity
import Paper7.CircuitLanguageExactWidthSharpShiftCosts

/-! Four physically executed row branches. The route tags, public
parameters and totalized sign list are file observers, not row replies.
Both matrix spins are read with the genuine zero-extended tape reader.
On legal matrix rows the two-length premise identifies them with the
ordered ports. This deliberately makes no claim about malformed raw files. -/
noncomputable section
namespace Paper7.DiagonalCompose.Dispatch
open NativeDfsControl.Files NativeDfsLeaf.MaskFile
open WordClass.Physical NativeDfsActive.Direct
open OrdinaryMenuProbe.SlotSpins
open DefinitionalCNF PermissionUniversalPathRead
open CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

def variableOK (bits : List Bool) : Bool :=
  decide ((∀q : Fin bits.length,spin bits q.val=false) ∨
          (∀q : Fin bits.length,spin bits q.val=true))
def clauseOK (bits signs : List Bool) : Bool :=
  decide (∃q : Fin bits.length,spin bits q.val=spin signs q.val)
def coefficient (p degree k b e : Nat) (right flag : Bool) (bits signs : List Bool) :
    FinitePrecision.Word p :=
  if right then
    if flag then (((PermissionUniversalPath.mat^degree) (spin bits 0) (spin bits 1) : Int) :
      FinitePrecision.Word p)
    else ((((padding b e 0 : Nat):Int) * (2:Int)^k : Int) : FinitePrecision.Word p)
  else if flag then (if clauseOK bits signs then 1 else 0)
       else if bits.isEmpty then 2 else (if variableOK bits then 1 else 0)

theorem bool_print {A : Type} {src : A→List Bool} (p : A→Nat) (v : A→Bool)
    (width : Num src p) (wide : ∀i,2≤p i) (value : Flag src v) :
    Prints src (fun i=>NativeBinary.encode (p i) (if v i then 1 else 0)) := by
  have one := CoefficientWords.seed_word src p width wide
  have zero := LocalBranches.two_low_bits p (fun _=>false) (fun _=>false) width wide
    (constant src [false]) (constant src [false])
  have z : Prints src (fun i=>NativeBinary.encode (p i) (0:FinitePrecision.Word (p i))) := by
    apply zero.congr
    intro i
    simp [NativeBinary.encode]
  apply (choose value one z).congr
  intro i
  cases v i <;> rfl

theorem variable_print {A : Type} {src : A→List Bool} (p : A→Nat)
    (bits : A→List Bool) (ports : Prints src bits)
    (width : Num src p) (wide : ∀i,2≤p i) :
    Prints src (fun i=>NativeBinary.encode (p i)
      (if (bits i).isEmpty then 2 else if variableOK (bits i) then 1 else 0)) := by
  have two := LocalBranches.two_low_bits p (fun _=>false) (fun _=>true)
    width wide (constant src [false]) (constant src [true])
  have asWord : Prints src (fun i=>NativeBinary.encode (p i) (2:FinitePrecision.Word (p i))) := by
    apply two.congr
    intro i
    have h : 2<2^p i :=
      (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (wide i))
    change BitStream.low (p i) 2 []=BitStream.low (p i) ((2:ZMod (2^p i)).val) []
    rw [show (2:ZMod (2^p i)).val=2 from by
      change ((2:Nat):ZMod (2^p i)).val=2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]]
  have ordinary := bool_print p _ width wide (LocalBranches.equal_row bits ports)
  apply (ports.ifEmpty asWord ordinary).congr
  intro i
  cases bits i <;> rfl

/-- Off-side behavior is not identified with a legal clause result.
The frozen chooser may execute both total printers; both are charged. -/
theorem checked_signs {A : Type} (src : A→List Bool) (on : A→Bool)
    (sign : A→List Bool) (test : Flag src on)
    (legal : Prints (src ∘ Subtype.val (p:=fun i=>on i=true))
      (sign ∘ Subtype.val)) :
    Prints src (fun i=>if on i then sign i else []) := by
  apply chooseOn src _ on test
  · apply legal.congr
    intro i
    simp [i.property]
  · apply (constant (src ∘ Subtype.val (p:=fun i=>on i=false)) []).congr
    intro i
    simp [i.property]

theorem print {A : Type} (src : A→List Bool)
    (p degree k b e : A→Nat) (right flag : A→Bool) (bits signs : A→List Bool)
    (width : Num src p) (wide : ∀i,2≤p i) (depth : Num src degree)
    (twos : Num src k) (threes : Num src b) (fives : Num src e)
    (side : Flag src right) (tag : Flag src flag)
    (ports : Prints src bits) (signs_ : Prints src signs) :
    Prints src (fun i=>NativeBinary.encode (p i)
      (coefficient (p i) (degree i) (k i) (b i) (e i) (right i) (flag i) (bits i) (signs i))) := by
  have lo : Flag src (fun i=>spin (bits i) 0) := at_bit ports (constant src (tally 0))
  have hi : Flag src (fun i=>spin (bits i) 1) := at_bit ports (constant src (tally 1))
  have matrix := CoefficientWords.matrix_branch src p degree _ _ width depth (lo.append hi)
  have isolated := CoefficientWords.isolated_branch src p k b e width wide twos threes fives
  have varResult := variable_print p bits ports width wide
  have clause := bool_print p _ width wide
    (LocalBranches.signed_row (fun i=>(bits i).length) bits signs ports.length_ ports signs_)
  apply (choose side (choose tag matrix isolated) (choose tag clause varResult)).congr
  intro i
  unfold coefficient variableOK clauseOK
  cases right i <;> cases flag i <;> simp

def request (h : Problem) (z : (Fin h.g.E→Bool) × Fin (h.g.V+h.g.H)) : List Bool :=
  h.ask z.2 (NativeDfsLeaf.OwnerFile.Query.mk h.geom z.1 z.2).ports

abbrev Star (h : Problem) := (Fin h.g.E→Bool) × Fin (h.g.V+h.g.H)
abbrev StarAt {A : Type} (h : A→Problem) := (a : A) × Star (h a)

def peakRequest (h : Problem) : Nat := 2*h.g.descriptor.length+2*h.g.width+h.g.E+2

theorem ask_bound (h : Problem) (z : Star h) :
    (request h z).length≤peakRequest h := by
  have card {v : Nat} (own : Fin h.g.E→Fin v) (q : Nat) :
      NativeDfsActive.History.portCount own q≤h.g.E := by
    unfold NativeDfsActive.History.portCount NativePhysicalSlots.slots
    simpa only [List.length_finRange] using List.length_filter_le (fun e=>decide ((own e).val=q)) (List.finRange h.g.E)
  have len : (NativeDfsLeaf.OwnerFile.Query.mk h.geom z.1 z.2).ports.length≤h.g.E := by
    rw [NativeDfsActive.History.query_length]
    unfold NativeDfsActive.History.arity
    split <;> apply card
  unfold request Problem.ask peakRequest
  rw [CountCompiler.Sharp.Shift.pair_length, CountCompiler.Sharp.Shift.pair_length,
    CircuitEncoding.Code.field_length]
  omega

theorem valid_from_print {A : Type} (h : A→Problem) (one : ∀a,(h a).g.ell=1)
    {w : StarAt h→List Bool}
    (printed : Prints (fun v=>request (h v.1) v.2) w)
    (same : ∀v : StarAt h, let H := h v.1
      let z := v.2
      let bits := (NativeDfsLeaf.OwnerFile.Query.mk H.geom z.1 z.2).ports
      w v = NativeBinary.encode H.g.p (H.entry z.2 bits 0)) :
    ∃D : Decider, ∃d : Fin D.k, ∃C e : Nat, ∀a L,
    (∀z : Star (h a),(request (h a) z).length≤L) →
    (h a).valid D d (C*(L+1)^e) (C*(L+1)^e) := by
  obtain ⟨D,d,C,e,run_⟩ := printed.returns
  refine ⟨D,d,C,e,?_⟩
  intro a L cap s i
  let z : Star (h a) := (s,i)
  obtain ⟨t,ht,ret⟩ := run_ ⟨a,z⟩
  rw [same ⟨a,z⟩] at ret
  have fee : t≤C*(L+1)^e := ht.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (cap z) 1) _))
  refine ⟨t,fee,?_⟩
  simpa [request,z,PermissionCoordinateInput.words,one a] using space_mono ret fee

#print axioms checked_signs
#print axioms ask_bound
#print axioms bool_print
#print axioms variable_print
#print axioms print
#print axioms valid_from_print
end Paper7.DiagonalCompose.Dispatch
