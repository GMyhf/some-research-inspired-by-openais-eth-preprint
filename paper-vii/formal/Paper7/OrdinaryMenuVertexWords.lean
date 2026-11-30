import Paper7.OrdinaryMenuSpinFiles
import Paper7.OrdinaryMenuVertexKind
import Paper7.OrdinaryMenuTruthWords

/-! Write each actual full extension-ring word in a native truth table.
A variable contributes the sum of its two compatible equality states.
All constants, including two at an isolated variable, are printed at the
declared precision, truncation length and modulus. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original NativeDfsLeaf NativeDfsLeaf.RingFiles
open OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
abbrev n {b:Bool}(p:Seen b):Native:=p.1.1
def shape {b:Bool}(p:Seen b):Bare.Problem:=⟨[],(n p).d.s,(n p).d.w,(n p).d.ell,0,0⟩
abbrev T {b:Bool}(p:Seen b):=Element (n p).d.s (n p).d.w (n p).d.ell
def word {b:Bool}(p:Seen b)(x:T p):=block (n p).d.s (n p).d.w (n p).d.ell x
private theorem field_file(b:Bool):Prints (row b) (fun p=>(n p).d.source):=
  (copy (row b)).first.first.second.first
theorem seed(b:Bool):Prints (row b) (Bare.Problem.source∘shape):=
  TruthWords.seed (fun p:Seen b=>(n p).d) (field_file b)
theorem literal (b c:Bool):Prints (row b) (fun p=>word p (if c then 1 else 0)):=
  TruthWords.literal (fun p:Seen b=>(n p).d) (field_file b) c
theorem indicator (b:Bool)(f:Seen b→Prop)[∀p,Decidable (f p)](yes:Flag (row b) (fun p=>decide (f p))):
    Prints (row b) (fun p=>word p (if f p then 1 else 0)):=
  TruthWords.indicator (fun p:Seen b=>(n p).d) (field_file b) f yes
theorem sum_ (b:Bool):Prints (row b) (fun p=>word p (eqval (every p.1 p.2 false) (every p.1 p.2 true):T p)):=by
  have out:=TruthWords.sum_ (fun p:Seen b=>(n p).d) (field_file b) (fun c p=>every p.1 p.2 c) (every_file b)
  apply out.congr
  intro p
  apply congrArg (word p)
  simp only [eqval,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem right_word:Prints (row false) (fun p=>(Target.site Native.q false p.1).value p.2):=by
  apply (sum_ false).congr;intro p;apply congrArg (word p);exact (right_table p.1 p.2).symm
theorem left_word:Prints (row true) (fun p=>(Target.site Native.q true p.1).value p.2):=by
  let f:=fun p:Seen true=>p.1
  let x:=copy (row true)
  let clause:=indicator true (fun p=>yesLit p.1 p.2) clause_file
  let inner:=MaskFile.choose (x.first.then_ (clause_flag.reindex f)) clause (literal true true)
  apply (MaskFile.choose (x.first.then_ (copy_flag.reindex f)) (sum_ true) inner).congr
  intro p
  change _=word p ((p.1.1.q.left p.1.2).table (fun j=>spin p.2 j.val))
  rw [left_table]
  cases h:tag p.1 <;>simp [rowval,←show tag p.1=p.1.1.l.kind (p.1.1.q.lefts p.1.2) from rfl,h,f,word]
theorem output(b:Bool):Prints (Vertex.spinSrc (s b)) (fun p=>(Target.site Native.q b p.1).value p.2):=by
  cases b with
  |false=>exact right_word
  |true=>exact left_word
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.output
