import Paper7.OrdinaryMenuLiteralNames
import Paper7.NativePublicNumberArithmetic

/-! A compact binary CNF whose declared variable count has the original
polynomial bound can be passed directly to the literal graph printer.
Both directions keep all four public address fields and the original
formula bytes, including isolated declared variable names. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf
open WordClass.Physical CircuitEncoding.Code
attribute [local irreducible] Prints Computes

private theorem length_power {X:Type} (s:X→Files.Word) (d:ℕ):
    Num s (fun x=>((s x).length+1)^d):=by
  induction d with
  | zero=>simpa only [pow_zero] using (constant s (tally 1))
  | succ d ih=>
    simpa only [pow_succ] using (NativePublicNumbers.mul s _ _ ih (copy s).length_.successor)

theorem declared {X:Type} (F:X→Formula) (C d:ℕ)
    (cap:∀x,(F x).n≤C*((CNFPad.raw (F x)).length+1)^d):
    Prints (CNFPad.raw∘F) (LiteralFiles.source∘F):=by
  let src:=CNFPad.raw∘F
  have capFile:=NativePublicNumbers.scale src C _ (length_power src d)
  have value (x:X):BinaryIndex.value (field (F x).b (F x).n)=(F x).n:=
    BinaryIndex.field_val _ _ (by have h:=CNFPad.old_range (F x);omega)
  have width:Prints src (fun x=>tally (F x).n):=by
    apply (CNFPad.bounded_number src _ _ (CNFPad.variables_binary.reindex F) capFile
      (fun x=>(value x).le.trans (cap x))).congr
    exact fun x=>congrArg tally (value x)
  exact width.both (copy src)

def address (body t probe coord digit:Files.Word):Files.Word:=pair (pair (pair body t) probe) (pair coord digit)

theorem address_map {X:Type} {s t:X→Files.Word} (converted:Prints s t)
    (pt probe coord digit:X→Files.Word):
    Prints (fun x=>address (s x) (pt x) (probe x) (coord x) (digit x))
      (fun x=>address (t x) (pt x) (probe x) (coord x) (digit x)):=by
  let f:=copy (fun x=>address (s x) (pt x) (probe x) (coord x) (digit x))
  exact (((f.first.first.first.then_ converted).both f.first.first.second).both f.first.second).both f.second

theorem original_addresses {X:Type} (F:X→Formula) (C d:ℕ)
    (cap:∀x,(F x).n≤C*((CNFPad.raw (F x)).length+1)^d) (pt probe coord digit:X→Files.Word):
    let raw:=fun x=>address (CNFPad.raw (F x)) (pt x) (probe x) (coord x) (digit x)
    let names:=fun x=>address (LiteralFiles.source (F x)) (pt x) (probe x) (coord x) (digit x)
    Prints raw names ∧ Prints names raw :=
  ⟨address_map (declared F C d cap) pt probe coord digit,
   address_map ((copy (LiteralFiles.source∘F)).second) pt probe coord digit⟩

#print axioms declared
#print axioms original_addresses
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
