import Paper7.NativeValueWeightThreshold
import Paper7.NativeValuePaddedWitness
import Paper7.NativeDfsRootedLeaf

/-! A real outer witness supplies every edge bit and precisely one fresh
threshold word. All dimensions, archive contents and coordinate addresses
come from the original selected frame. -/
noncomputable section
namespace Paper7.NativeValueOracle.Contraction
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule

set_option maxHeartbeats 2500000
attribute [local irreducible] Computes Prints OneRound
variable {α:Type} (node:α→Leaf)
structure Address where
  index_:α
  r:Fin (node index_).n.ell
  i:Fin (degree (node index_).n.scale)

abbrev Address.leaf (q:Address node):=node q.index_
abbrev Address.E (q:Address node):=q.leaf.n.graph.E
abbrev Address.w (q:Address node):=q.leaf.n.p
abbrev Address.N (q:Address node):=q.E+q.w

def Address.file (q:Address node):Files.Word:=pair q.leaf.r.source (pair (tally q.r.val) (tally q.i.val))
abbrev Witness:=Padding.Var (@Address.N α node)
def mask_ (p:Witness node):Mask.Item node:=⟨p.1.index_,(GlobalParityModulusCoins.cut p.1.E p.1.w p.2).1⟩
def fresh_ (p:Witness node):Fin p.1.w→Bool:=fun i=>(GlobalParityModulusCoins.cut p.1.E p.1.w p.2).2 i.rev

def test (p:Witness node):Weight.Test:=⟨Mask.bank node (mask_ node p),p.1.r,p.1.i,fresh_ node p⟩
def Witness.source (p:Witness node):Files.Word:=pair p.1.file (List.ofFn p.2)

theorem layout:Prints (@Address.file α node) (fun q=>q.leaf.r.leaf.source):=
  (copy (Address.file node)).first.then_ (Rooted.sourceFile.reindex (fun q:Address node=>q.leaf.r))

theorem witness_size:Prints (@Address.file α node) (fun q=>tally q.N):=
  (layout node).second.second.second.second.second.tallyAdd (layout node).second.second.first

theorem questions (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node)):
    OneRound (CountBits.oracle O) (Witness.source node) (fun p=>(test node p).source):=by
  let src:=Witness.source node
  have p:=copy src
  let index_:=fun t:Witness node=>t.1
  have parent:Prints src (fun t=>t.1.leaf.r.leaf.source):=p.first.then_ ((layout node).reindex index_)
  let pre:=fun t:Witness node=>List.ofFn (mask_ node t).2
  let suf:=fun t:Witness node=>List.ofFn (GlobalParityModulusCoins.cut t.1.E t.1.w t.2).2
  have limbs:Prints src (fun t=>pre t++suf t):=p.second.congr (fun t=>List.ofFn_add)
  have halves:Prints src (fun t=>pair (pre t) (suf t)):=
    (parent.second.second.second.second.second.both limbs).then_ (splitAt_ pre suf (fun t=>tally t.1.E)
      (fun _=>by simp only [tally,List.length_replicate,pre,List.length_ofFn];rfl))
  have current:Prints src (fun t=>Mask.source node (mask_ node t)):=parent.both halves.first
  have replies:=OneRound.before current.computes ((Mask.staged node O std roots).reindex (mask_ node))
  have e:Prints src (fun t=>tally (degree t.1.leaf.n.scale)):=
    p.first.first.then_ (Rooted.extension.reindex (fun t:Witness node=>t.1.leaf.r))
  have l:Prints src (fun t=>Weight.label (degree t.1.leaf.n.scale) t.1.r.val t.1.i.val):=e.both p.first.second
  have threshold:Prints src (fun t=>Weight.low (fresh_ node t)):=by
    apply halves.second.congr;intro t
    apply congrArg List.ofFn;funext i;change _=(GlobalParityModulusCoins.cut t.1.E t.1.w t.2).2 i.rev.rev
    rw [Fin.rev_rev]
  exact OneRound.left_data O std (l.both threshold) replies

theorem count_file (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ ∀q:Address node,F (Fields.word q.file)=
      Nat.card {w:Fin q.N→Bool//(test node ⟨q,w⟩).array.verdict=true}:=
  Padding.count (α:=Address node) O std (Address.file node) (Address.N node) (witness_size node) (fun w:Witness node=>(test node w).source)
    (fun w:Witness node=>(test node w).array.verdict) (questions node O std roots) (Weight.after_product.reindex (test node))

end Paper7.NativeValueOracle.Contraction
#print axioms Paper7.NativeValueOracle.Contraction.count_file
