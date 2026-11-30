import Paper7.OrdinaryMenuLiteralNames
import Paper7.AlgebraPermissionIndexedFile
import Paper7.NativeValueBinaryIndex

/-! The original indexed parser recovers the same named signed formula at
each adequate advertised pointer width. It returns the exact unconsumed
suffix. The parsed value can then be written at its original canonical width. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open PermissionIndexedFile CircuitEncoding.Code DefinitionalCNF NativeDfsControl NativeDfsControl.Files NativeValueOracle
open scoped Classical

def wide {n:ℕ} (B:ℕ) (F:CNF (Fin n)):Files.Word:=
  List.replicate B true++[false]++field B n++field B F.length++PermissionIndexedFile.clauses B F

theorem read_wide {n:ℕ} (B:ℕ) (F:CNF (Fin n)) (nr:n<2^B) (fr:F.length<2^B) (tail:Files.Word):
    PermissionIndexedFile.parse (wide B F++tail)=some (⟨n,F⟩,tail):=by
  simp only [wide,List.append_assoc,List.cons_append,List.nil_append,PermissionIndexedFile.parse,
    unary_ok,bind,pure,Option.bind_some,read_field B n nr,read_field B F.length fr,clauses_read B nr.le]

def canonical (bytes:Files.Word):Option (Files.Word×Files.Word):=do
  let x←PermissionIndexedFile.parse bytes
  return (PermissionIndexedFile.write x.1.2,x.2)

theorem normalize_wide {n:ℕ} (B:ℕ) (F:CNF (Fin n)) (nr:n<2^B) (fr:F.length<2^B) (tail:Files.Word):
    canonical (wide B F++tail)=some (PermissionIndexedFile.write F,tail):=by
  simp only [canonical,read_wide B F nr fr tail,bind,pure,Option.bind_some]

theorem same_value {a b:Files.Word} {p:Pack} {s t:Files.Word}
    (ha:PermissionIndexedFile.parse a=some (p,s)) (hb:PermissionIndexedFile.parse b=some (p,t)):
    (canonical a).map Prod.fst=(canonical b).map Prod.fst:=by
  simp only [canonical,ha,hb,bind,pure,Option.bind_some,Option.map_some]

theorem canonical_faithful (x y:Formula) (same:CNFPad.raw x=CNFPad.raw y):x=y:=by
  have hx:PermissionIndexedFile.parse (CNFPad.raw x)=some (⟨x.n,x.F⟩,[]):=by
    simpa only [List.append_nil] using PermissionIndexedFile.read x.F []
  have hy:PermissionIndexedFile.parse (CNFPad.raw y)=some (⟨y.n,y.F⟩,[]):=by
    simpa only [List.append_nil] using PermissionIndexedFile.read y.F []
  have e:=congrArg (fun z:Pack×Files.Word=>z.1) (Option.some.inj ((hx.symm.trans (congrArg PermissionIndexedFile.parse same)).trans hy))
  rcases x with ⟨nx,Fx,threeX⟩
  rcases y with ⟨ny,Fy,threeY⟩
  change (⟨nx,Fx⟩:Pack)=⟨ny,Fy⟩ at e
  cases e
  rfl

#print axioms read_wide
#print axioms same_value
#print axioms canonical_faithful
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
