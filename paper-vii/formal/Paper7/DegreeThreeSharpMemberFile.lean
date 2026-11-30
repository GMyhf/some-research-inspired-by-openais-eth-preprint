import Paper7.DegreeThreeSharpMembership
import Paper7.MainUniformSumDispatch

/-! On an unadvised graph file alone a uniform #P function counts its
cycles. The witness verifier physically checks all n² candidate bits,
including zeros on nonedges, degrees and connectedness. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.SharpMembership
open Synthesis HamiltonianWitness PermanentEncoding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages NativeValueOracle MainUniform MainUniform.Numbers
open PermissionBridgeOrdinary CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Computes Prints
abbrev Job:=Σp:Host,Fin p.slots→Bool
def raw (j:Job):Word:=pair j.1.raw (List.ofFn j.2)
def inspect_ (j:Job):CanonicalDecision.Input:=⟨j.1.graph.n,j.1.graph.edge,j.1.material j.2,j.1.root⟩
theorem slots_file:Numbers.N Host.raw Host.slots:=by
  have n:Numbers.N Host.raw (fun p=>p.graph.n):=(copy Host.raw).computes.first
  exact mul n n

theorem marks_file:Computes raw (fun j=>table j.2):=by
  exact (copy raw).computes.second.congr (fun j=>(table_ofFn j.2).symm)
theorem clean_file:Computes raw (fun j=>[decide (j.1.clean j.2)]):=by
  let n:=fun j:Job=>j.1.slots
  let s:=SumDispatch.key raw (n:=n)
  let bad:=fun (j:Job) (i:Fin (n j))=>j.2 i && !(j.1.graph.cells i)
  have host:Computes s (raw∘Sigma.fst):=SumDispatch.source raw n
  have xs:=table_read (fun z:SumDispatch.Item n=>z.1.1.slots) (fun z=>z.1.2) Sigma.snd (SumDispatch.ordinal raw n)
    (host.then_ (marks_file.reindex Sigma.fst))
  have ys:=table_read (fun z:SumDispatch.Item n=>z.1.1.slots) (fun z=>z.1.1.graph.cells) Sigma.snd (SumDispatch.ordinal raw n)
    host.first.second
  have flags:=table_write raw n bad ((copy raw).computes.first.then_ (slots_file.reindex Sigma.fst)) (and_ xs (negate ys))
  apply (negate (table_exists n bad flags)).congr
  intro j;apply congrArg (fun v:Bool=>[v]);apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_exists,bad,Bool.and_eq_true]
  constructor
  · intro f i h;cases g:j.1.graph.cells i
    · exact (f i ⟨h,g⟩).elim
    · rfl
  · intro h i a;exact Bool.noConfusion ((h i a.1).symm.trans a.2)

theorem checked_file:Computes raw (fun j=>[j.1.take j.2]):=by
  let n:Numbers.N raw (fun j:Job=>j.1.graph.n):=(copy raw).computes.first.first
  have m:Computes raw (fun j=>(inspect_ j).marks.raw):=by
    apply (n.both marks_file).congr;intro j;unfold CanonicalDecision.Input.marks GraphFile.raw
    apply congrArg (pair (tally j.1.graph.n));apply congrArg table;funext i
    change j.2 i=j.2 (finProdFinEquiv (finProdFinEquiv.symm i));rw [Equiv.apply_symm_apply]
  have f:Computes raw (CanonicalDecision.Input.raw∘inspect_):=(copy raw).computes.first.both (m.both (const raw 0))
  exact and_ clean_file (f.then_ (CanonicalDecision.Input.original.reindex inspect_))

theorem original:∃F:Input→ℕ,ReductionLanguages.SharpP F ∧
    ∀p:Host,F (Fields.word p.raw)=Nat.card p.Cycles:=by
  obtain ⟨F,sharp,correct⟩:=Padding.ordinary Host.raw Host.slots (Capped.totalize slots_file) (fun j:Job=>j.1.take j.2) (Capped.totalize checked_file)
  exact ⟨F,sharp,fun p=>(correct p).trans (Nat.card_congr p.selectedCycle)⟩
end Paper7.DegreeThreeHamiltonian.SharpMembership
#print axioms Paper7.DegreeThreeHamiltonian.SharpMembership.original
