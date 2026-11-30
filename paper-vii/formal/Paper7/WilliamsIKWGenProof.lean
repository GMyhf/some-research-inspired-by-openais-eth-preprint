import Paper7.WilliamsIKWGeneratorInput
import Paper7.NativeValueVerifierZero

noncomputable section
namespace Paper7.WilliamsIKW.Generator
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open MainUniform.SparseLogic CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WilliamsCertificate
theorem verified {α:Type} {s raw:α→Word} (V:ReductionLanguages.Verifier) (input:Computes s raw):
    Test s (fun x=>Accepts V.decider (Fields.word (raw x))):=by
  let D:=V.decider;let a:=V.coefficient;let e:=V.degree
  let r:=fun x=>Fields.word (raw x)
  have src:Computes s (Fields.bits∘r):=input.congr (fun x=>(Fields.bits_word _).symm)
  have machine:=src.then_ ((GlobalParityClockedVerifier.simulated D a e).computes.reindex r)
  apply machine.congr;intro x;dsimp only [Function.comp_apply];congr 1;apply Bool.eq_iff_iff.mpr;rw [yes]
  exact NativeValueOracle.CNFRoot.original_clock V (r x)
namespace Guess
variable (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape)
theorem segment {α:Type} {s:α→Word} {l cap:α→ℕ} (w:(x:α)→Fin (cap x)→Bool)
    (ix:(x:α)→Fin (l x)→Fin (cap x)) (len:N s l) (data_:Computes s (fun x=>List.ofFn (w x)))
    (index:N (key s (n:=l)) (fun t=>(ix t.1 t.2).val)):Computes s (fun x=>List.ofFn (fun j=>w x (ix x j))):=by
  let t:=key s (n:=l);let old:=source s l
  have row:=FilterRank.bit_ t (cap∘Sigma.fst) (fun z i=>w z.1 i) (fun z=>ix z.1 z.2) (old.then_ (data_.reindex Sigma.fst)) index
  exact ClausePrefix.Raw.bitsFrom _ _ len row
attribute [local irreducible] Setting.cap Universal.space
theorem table_file:Computes (F p A k S) (fun g=>List.ofFn g.table):=
  segment (s:=F p A k S) (l:=fun g=>2^g.m) (cap:=fun g=>g.h.cap) (fun g=>g.w) (fun g i=>i.castLE ((Nat.le_add_right ..).trans g.r.budget.witness_room))
    (table_len p A k S) parts.2 (ordinal _ _)
theorem proof_file:Computes (F p A k S) (fun g=>List.ofFn g.proof_):=by
  let src:=F p A k S;let t:=key src (n:=P)
  have offset:N t (fun z=>2^z.1.m):=(source src P).then_ ((table_len p A k S).reindex Sigma.fst)
  exact segment (s:=src) (l:=P) (cap:=fun g=>g.h.cap) (fun g=>g.w) (fun g i=>⟨2^g.m+i.val,(Nat.add_lt_add_left i.isLt _).trans_le g.r.budget.witness_room⟩)
    (proof_size p A k S) parts.2 (plus offset (ordinal src P))
theorem hard_file (pos:0<A):Computes (F p A k S) (fun g=>(WilliamsIKW.sample p A pos g.h.u g.table).file):=by
  let src:=F p A k S
  have clk:=mul (const src A) (plus (len p A k S) (const src 1))
  have head:=((table_len p A k S).both (clk.both ((Guess.src p A k S).both (constant src []).computes)))
  apply (head.both (table_file p A k S)).congr;intro g
  change Files.pair _ (List.ofFn g.table)=Files.pair (_++[]) (List.ofFn g.table++[])
  rw [List.append_nil,List.append_nil];rfl
end Guess
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.Guess.hard_file
