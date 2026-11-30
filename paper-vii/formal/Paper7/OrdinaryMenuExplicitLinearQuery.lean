import Paper7.GlobalLayoutCatalogWriter
import Paper7.OrdinaryMenuExplicitBounds
import Paper7.OrdinaryMenuCompactQuestions

/-! The linear packing emits its complete list of original high-bit addresses
on compact raw CNFs. A single counting call answers each such address
at the declared polynomial scale. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear
open NormalBarrier.QuotientRecovery
open Layout Layout.RootJob NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
variable {δ:ℕ} (three:3≤δ)
def body (q:Group (δ:=δ) three):Formula:=q.1.1.l.p
def node (q:Group (δ:=δ) three):=tally (point three q.1).val.val
def probe (q:Group (δ:=δ) three):=tally (rowPair three q).1.val
def coord (q:Group (δ:=δ) three):=tally (rowPair three q).2.val
def digit (q:Group (δ:=δ) three):=tally (hit three q).digit.val
def query (q:Group (δ:=δ) three):=address (CNFPad.raw (body three q)) (node three q) (probe three q) (coord three q) (digit three q)
def batch (j:RootJob δ):=List.ofFn (fun i=>query three (blockOf three ⟨j,i⟩))

theorem issued : Prints (RootJob.raw (δ:=δ)) (fun j=>FoldFiles.frames (batch three j)):=by
  have raw:Prints (compact (δ:=δ) three) (query three):=
    address_map (((copy LiteralFiles.source).second).reindex (body three)) (node three) (probe three) (coord three) (digit three)
  exact GlobalLayout.CatalogWriter.frames (fun (j:RootJob δ) i=>query three (blockOf three ⟨j,i⟩)) (total_file three)
    ((current three).then_ (((compact_file three).then_ raw).reindex (blockOf three)))

theorem one (C e:ℕ) : ∃K:Files.Word→Bool,Nonempty (CountingLanguage.OneCount K) ∧
    ∀q:Group (δ:=δ) three,bounded C e (body three q)→K (query three q)=(hit three q).answer:=by
  obtain ⟨L,⟨machine⟩,agree⟩:=compact_language three
  let V:Type:={q:Group (δ:=δ) three//bounded C e (body three q)}
  let item:V→Group three:=Subtype.val
  obtain ⟨K,k,yes⟩:=binary_addresses (body three∘item) C e (fun p:V=>p.property)
    (node three∘item) (probe three∘item) (coord three∘item) (digit three∘item) machine
  exact ⟨K,k,fun q fit=>(yes (⟨q,fit⟩:V)).trans (agree q)⟩

def fullAddress (raw:Files.Word) (z:High_ (δ:=δ) three):Files.Word:=
  address raw (tally (point three z.val.1.1.1).val.val) (tally z.val.1.1.2.val)
    (tally z.val.1.2.val) (tally z.val.2.val)

theorem full_fields (raw:Files.Word) (z:High_ (δ:=δ) three):
    let q:=member_ three z
    address raw (node three q) (probe three q) (coord three q) (digit three q)=fullAddress three raw z:=by
  change address raw (tally (point three z.val.1.1.1).val.val) (tally (rowPair three (member_ three z)).1.val)
    (tally (rowPair three (member_ three z)).2.val)
    (tally ((localPair three (member_ three z)).2.val+cutoff_ z.val.1.1.1.1))=
    address raw (tally (point three z.val.1.1.1).val.val) (tally z.val.1.1.2.val) (tally z.val.1.2.val) (tally z.val.2.val)
  rw [rowOf,digitOf]

theorem full_value (z:High_ (δ:=δ) three):(hit three (member_ three z)).answer=bit_ three z.val:=by
  simpa only [demand,roundtrip] using meaning three z

theorem all_addresses (K:Files.Word→Bool) (C e:ℕ)
    (valid:∀q:Group (δ:=δ) three,bounded C e (body three q)→K (query three q)=(hit three q).answer)
    (z:High_ (δ:=δ) three) (cap:bounded C e z.val.1.1.1.1.l.p):
    K (fullAddress three (CNFPad.raw z.val.1.1.1.1.l.p) z)=bit_ three z.val:=
  (congrArg K (full_fields three _ z)).symm.trans ((valid (member_ three z) cap).trans (full_value three z))

#print axioms issued
#print axioms one
#print axioms all_addresses
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear
