import Paper7.AlgebraCoreOrdinaryPermissionWriter
import Paper7.AlgebraPermissionCoreFamily

/-! A physical subcube can be encoded by its fixed baseline and the
bitmap of its freely selected internal copies. Replacing those real
bits by a constructed internal graph reproduces exactly the same
original adaptive subcube for every outer setting. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary.Subcube
open Finset CopyCuts PermissionCoreSigns PermissionCoreFamily
open scoped Classical

variable {N K:ℕ} {I O:Type} [Fintype I]
  {P:PermissionProbeTranscript.Program (Edge N) K O}
  {hist:PermissionBundleFrame.Frame (Edge N) K×O} {root:Fin N}
  {R:Finset (Fin N)} {a d:R} (f:Family (I:=I) P hist root R a d)

def selected (p:Port N K):Bool:=decide (∃e:Internal hist.1 R,f.pins (.inr e)=p)
def bits (g:Fin N→Fin N→Bool) (e:Internal hist.1 R):Bool:=g e.val.val.1 e.val.val.2

theorem same (ends:∀e:Internal hist.1 R,(f.pins (.inr e)).1=e.val)
    (sig:I→Bool→Bool) (g:Fin N→Fin N→Bool) (p:Port N K):
    (if selected f p then g p.1.val.1 p.1.val.2 else f.input sig (fun _=>false) p)=
      f.input sig (bits g) p:=by
  by_cases choose:∃e:Internal hist.1 R,f.pins (.inr e)=p
  · obtain ⟨e,rfl⟩:=choose
    rw [show selected f (f.pins (.inr e))=true from decide_eq_true ⟨e,rfl⟩,
      if_pos rfl,f.core,ends]
    rfl
  · rw [show selected f p=false from decide_eq_false choose,if_neg (by decide:false≠true)]
    by_cases outer:∃i:I×Bool,f.pins (.inl i)=p
    · obtain ⟨i,rfl⟩:=outer
      rw [f.outer,f.outer]
    · apply f.frozen
      rintro (i|e) eq
      · exact outer ⟨i,eq⟩
      · exact choose ⟨e,eq⟩

end Paper7.PermissionCoreOrdinary.Subcube
#print axioms Paper7.PermissionCoreOrdinary.Subcube.same
