import Paper7.OrdinaryMenuParsedCNF
import Paper7.OrdinaryMenuExplicitCNFCap
import Paper7.NativeDfsNumberedField
import Paper7.NativeValueWordCompare

/-! For a fixed semantic formula, the comparison word at a varying
advertised pointer width is built by an ordinary bit program. All input
bytes used to obtain that width belong to the original file. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical DefinitionalCNF
open PermissionIndexedFile CircuitEncoding.Code CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform Numbers
attribute [local irreducible] Prints Computes

structure View where
  p:Formula
  B:ℕ
  tail:Files.Word
  names:p.n<2^B
  rows:p.m<2^B

def input (v:View):Files.Word:=wide v.B v.p.F++v.tail
theorem input_parsed (v:View):PermissionIndexedFile.parse (input v)=some (⟨v.p.n,v.p.F⟩,v.tail):=
  read_wide v.B v.p.F v.names v.rows v.tail

def rest (v:View):Files.Word:=
  field v.B v.p.n++field v.B v.p.m++PermissionIndexedFile.clauses v.B v.p.F++v.tail

theorem header_width:Num input View.B:=by
  have bytes:Prints input (fun v=>Fields.unary v.B++rest v):=by
    apply (copy input).congr
    intro v
    simp only [input,wide,Fields.unary,rest,NativeValueOracle.CNFPad.Job.m,List.append_assoc]
  exact bytes.then_ (unaryHead View.B rest)

theorem fixed_file {X:Type} (s:X→Files.Word) (B:X→ℕ) (p:Formula) (width:Num s B)
    (names:∀x,p.n<2^(B x)) (rows:∀x,p.m<2^(B x)):
    Prints s (fun x=>wide (B x) p.F):=by
  have lit (c:Clause (Fin p.n)):Prints s (fun x=>PermissionIndexedFile.literals (B x) c):=by
    induction c with
    | nil=>exact constant s []
    | cons h c ih=>
      have addr:=binaryId s B (fun _=>h.1.val) width (constant s (tally h.1.val)) (fun x=>h.1.isLt.trans (names x))
      exact ((constant s [h.2]).append addr).append ih
  have emit (F:CNF (Fin p.n)):Prints s (fun x=>PermissionIndexedFile.clauses (B x) F):=by
    induction F with
    | nil=>exact constant s []
    | cons c F ih=>
      exact ((constant s (List.replicate c.length true++[false])).append (lit c)).append ih
  have n:=binaryId s B (fun _=>p.n) width (constant s (tally p.n)) names
  have m:=binaryId s B (fun _=>p.m) width (constant s (tally p.m)) rows
  exact (((width.append (constant s [false])).append n).append m).append (emit p.F)

def least (p:Formula):ℕ:=max (Nat.clog 2 (p.n+1)) (Nat.clog 2 (p.m+1))
theorem need (v:View):least v.p≤v.B:=max_le
  ((Nat.clog_le_iff_le_pow (by decide)).2 v.names) ((Nat.clog_le_iff_le_pow (by decide)).2 v.rows)

def testWidth (p:Formula) (v:View):ℕ:=max v.B (least p)
theorem candidate (p:Formula):Prints input (fun v=>wide (testWidth p v) p.F):=by
  have width:Num input (testWidth p):=by
    apply (NativePublicNumbers.add input View.B (fun v=>least p-v.B) header_width
      (NativePublicNumbers.sub input (fun _=>least p) View.B (constant input (tally (least p))) header_width)).congr
    intro v
    apply congrArg tally
    unfold testWidth
    omega
  apply fixed_file input (testWidth p) p width
  · intro v
    exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mp ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · intro v
    exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mp ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

#print axioms header_width
#print axioms fixed_file
#print axioms candidate
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
