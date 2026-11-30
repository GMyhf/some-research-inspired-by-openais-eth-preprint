import Paper7.DegreeThreeCompilerModels
import Paper7.DegreeThreeSequenceStructure
import Paper7.DegreeThreeBaseDegree

/-! The actual printed graph has degree at most three and, for live
source tables, no parallel edges. Its ordinary cycle count is exact. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Compiler
open Equiv
open scoped Classical

theorem variable_pending (p:Input) (live:p.T.Live) (v:Fin p.n):
    (Initial.indexed p.n p.m).Touches (List.ofFn (request p)) (Base.variableSignal v):=by
  obtain ⟨c,j,eq⟩:=live v
  refine ⟨request p (finProdFinEquiv (c,j)),List.mem_ofFn.mpr ⟨finProdFinEquiv (c,j),rfl⟩,.inl ?_⟩
  rw [left_signal]
  simp only [owner,symm_apply_apply,eq]

theorem indexed_pending (p:Input) (live:p.T.Live):
    (Initial.indexed p.n p.m).PendingSimple (List.ofFn (request p)):=by
  intro e f hs hd
  rcases Base.parallel_cases e f hs hd with eq|⟨v,⟨_,hf⟩|⟨_,he⟩⟩
  · exact .inl eq
  · refine .inr (.inr ?_)
    rw [hf]
    exact variable_pending p live v
  · refine .inr (.inl ?_)
    rw [he]
    exact variable_pending p live v

theorem loopless (p:Input):(target p).graph.Loopless:=
  (initial p).G.sequence_loopless (initial p).sound (initial p).pending
    ((Initial.represents p.n p.m).loopless Base.loopless)

theorem subcubic (p:Input):(target p).graph.Subcubic:=
  (initial p).G.sequence_subcubic (initial p).sound (initial p).pending
    ((Initial.represents p.n p.m).loopless Base.loopless)
    ((Initial.represents p.n p.m).subcubic Base.subcubic)

theorem simple (p:Input) (live:p.T.Live):
    Function.Injective (fun e=>((target p).graph.src e,(target p).graph.dst e)):=
  (initial p).G.sequence_simple (initial p).sound (initial p).pending
    ((Initial.represents p.n p.m).pending _ (indexed_pending p live))

theorem vertices (p:Input):(target p).N=2*p.n+36*p.m+3:=by
  have h:=((initial p).G.sequence_sizes (initial p).sound (initial p).pending).1
  change (target p).N= _ at h
  rw [h]
  simp only [initial,Initial.record,Base.N,List.length_ofFn]
  omega

def permutations (p:Input) (live:p.T.Live):p.T.Models≃(target p).graph.Supported:=
  (tours p).trans ((target p).graph.simple_equiv (simple p live))

theorem cycles (p:Input) (live:p.T.Live):
    Nat.card p.T.Models=Nat.card (target p).graph.Supported:=Nat.card_congr (permutations p live)

end Paper7.DegreeThreeHamiltonian.Compiler
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.subcubic
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.cycles
