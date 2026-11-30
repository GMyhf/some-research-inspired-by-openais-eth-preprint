import HistogramEntryFile
import HistogramSemiring
import NativeRawDispatcher

/-! A charged physical low-precision histogram callback. The four right
matrix entries are selected from the actual ordered pair of port bits, not
from a table of answers. Left clause and variable predicates are physically
evaluated from the original signed rows. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace Paper7.DiagonalCompose.HistogramDispatch
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsLeaf.MaskFile
open OrdinaryMenuProbe.SlotSpins
open Paper7.DiagonalClockAudit.HistogramEntryFile
open PermissionCoordinateInput

def allowed (right tag : Bool) (bits signs : List Bool) : Bool :=
  if right then true else if tag then Dispatch.clauseOK bits signs else Dispatch.variableOK bits

def exponent (B : ℕ) (right tag : Bool) (bits : List Bool) : ℕ :=
  if right && tag then B^(DiagonalHistogram.kind (spin bits 0) (spin bits 1)).val else 0

theorem physical {A : Type} (src : A→Word)
    (w ell B : A→ℕ) (right tag : A→Bool) (bits signs : A→List Bool)
    (W : Num src w) (L : Num src ell) (base : Num src B) (pos : ∀ a,1≤w a)
    (side : Flag src right) (activity : Flag src tag)
    (ports : Prints src bits) (signs_ : Prints src signs) :
    Prints src (fun a=>words (w a) (ell a)
      (fun i=>coeff (w a) (exponent (B a) (right a) (tag a) (bits a)) i
        (allowed (right a) (tag a) (bits a) (signs a)))) := by
  have clause : Flag src (fun a=>Dispatch.clauseOK (bits a) (signs a)) :=
    LocalBranches.signed_row (fun a=>(bits a).length) bits signs ports.length_ ports signs_
  have varFlag : Flag src (fun a=>Dispatch.variableOK (bits a)) :=
    LocalBranches.equal_row bits ports
  have ok : Flag src (fun a=>allowed (right a) (tag a) (bits a) (signs a)) := by
    apply (choose side (constant src [true]) (choose activity clause varFlag)).congr
    intro a
    unfold allowed
    cases hr : right a <;> cases ht : tag a <;> simp [*]
  have lo : Flag src (fun a=>spin (bits a) 0) := at_bit ports (constant src (tally 0))
  have hi : Flag src (fun a=>spin (bits a) 1) := at_bit ports (constant src (tally 1))
  have b2 : Num src (fun a=>B a*B a) :=
    Capped.totalize (MainUniform.Numbers.mul base.computes base.computes)
  have b3 : Num src (fun a=>B a*B a*B a) :=
    Capped.totalize (MainUniform.Numbers.mul b2.computes base.computes)
  have e : Num src (fun a=>exponent (B a) (right a) (tag a) (bits a)) := by
    apply (choose (ChoiceGrid.and_ side activity)
      (choose lo (choose hi b3 b2) (choose hi base (constant src (tally 1))))
      (constant src (tally 0))).congr
    intro a
    unfold exponent DiagonalHistogram.kind
    cases hr : right a <;> cases ht : tag a <;> cases h0 : spin (bits a) 0 <;>
      cases h1 : spin (bits a) 1 <;> simp [*] <;> congr 1 <;> ring
  exact DiagonalClockAudit.HistogramEntryFile.print src w ell _ _ W L e ok pos

def answer (h : NativeDfsActive.Direct.Problem) (z : Dispatch.Star h) : Word :=
  words h.g.p h.g.ell (h.entry z.2 (NativeDfsLeaf.OwnerFile.Query.mk h.geom z.1 z.2).ports)

/-- Unlike the scalar author's dispatcher wrapper, this does not impose
ell=1: every coefficient is printed, and both time and space are charged. -/
theorem valid_from_print {A : Type} (h : A→NativeDfsActive.Direct.Problem)
    (printed : Prints (fun v : Dispatch.StarAt h=>Dispatch.request (h v.1) v.2)
      (fun v=>answer (h v.1) v.2)) :
    ∃D : ReductionLanguages.Decider, ∃d : Fin D.k, ∃C e : Nat, ∀a,
      let T := C*(Dispatch.peakRequest (h a)+1)^e
      (h a).valid D d T T := by
  obtain ⟨D,d,C,e,run_⟩ := printed.returns
  refine ⟨D,d,C,e,?_⟩
  intro a
  dsimp only
  intro σ i
  let z : Dispatch.Star (h a) := (σ,i)
  obtain ⟨t,ht,ret⟩ := run_ ⟨a,z⟩
  have fee := ht.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Dispatch.ask_bound (h a) z) 1) e))
  exact ⟨t,fee,NativeDfsControl.Files.space_mono ret fee⟩

#print axioms physical
#print axioms valid_from_print
end Paper7.DiagonalCompose.HistogramDispatch
