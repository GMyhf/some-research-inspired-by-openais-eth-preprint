import Paper7.OrdinaryMenuVariableHeader

/-! The finite semantic correction recognizes a single candidate formula
on the original byte input by comparing the prefix at the *parsed* width.
The parser's exact leftover may have any length or contents. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open PermissionIndexedFile DefinitionalCNF CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform Numbers
open scoped Classical
attribute [local irreducible] Prints Computes

private theorem prefix_file {X:Type} {s xs:X→Files.Word} {w:X→ℕ}
    (written:Prints s xs) (width:Num s w):Prints s (fun a=>(xs a).take (w a)):=by
  let first:=fun x=>(xs x).take (w x)
  let rest:=fun x=>(xs x).drop (w x)
  have len:N s (fun a=>(first a).length):=by
    apply (minus width.computes (minus width.computes written.length_.computes)).congr
    intro a
    apply congrArg tally
    simp only [first,List.length_take]
    omega
  have original:=written.congr (fun a=>(List.take_append_drop (w a) (xs a)).symm)
  exact Capped.totalize (between (l:=fun _:X=>([]:Files.Word)) (r:=rest) (const s 0) len original.computes)

def expected (p:Formula) (v:View):=wide (testWidth p v) p.F

theorem displayed (p:Formula) (v:View):
    (input v).take (expected p v).length=expected p v ↔ v.p=p:=by
  constructor
  · intro match_
    have split:=List.take_append_drop (expected p v).length (input v)
    rw [match_] at split
    have n:p.n<2^(testWidth p v):=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mp ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    have m:p.m<2^(testWidth p v):=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mp ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    have target:=read_wide (testWidth p v) p.F n m ((input v).drop (expected p v).length)
    have both:=Option.some.inj (((input_parsed v).symm.trans (congrArg PermissionIndexedFile.parse split).symm).trans target)
    have pack:=congrArg Prod.fst both
    exact canonical_faithful v.p p (congrArg (fun d:Pack=>PermissionIndexedFile.write d.2) pack)
  · rintro rfl
    unfold expected testWidth
    rw [max_eq_left (need v)]
    exact List.take_left

theorem semantic_flag (p:Formula):Flag input (fun v=>decide (v.p=p)):=by
  have key:=candidate p
  have sample:=prefix_file (copy input) key.length_
  let parts:=fun v:View=>((input v).take (expected p v).length,expected p v)
  apply ((sample.both key).then_ (WordCompare.equal.reindex parts)).congr
  intro v
  apply congrArg (fun b:Bool=>[b])
  exact decide_eq_decide.mpr (displayed p v)

#print axioms displayed
#print axioms semantic_flag
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
