import Paper7.WilliamsIKWSeeds
import Paper7.WilliamsIKWGenProof

/-! A complete challenge string is printed from a single seed ordinal.
Every field lookup, graph-polynomial evaluation, and extension evaluation
is performed by ordinary tape programs operating on the actual files. -/
noncomputable section
namespace Paper7.WilliamsIKW.Generator
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open MainUniform.SparseLogic CircuitLanguages CircuitLanguages.Preparation CircuitEncoding ReductionLanguages
namespace Guess
variable {p:WilliamsHierarchy.Program} {A k:ℕ} {S:Shape}
def size (g:Guess p A k S):ℕ:=Setting.seeds p A g.h
abbrev Seed:=Item (size (p:=p) (A:=A) (k:=k) (S:=S))
def fileSeed (z:Seed (p:=p) (A:=A) (k:=k) (S:=S)):Word:=key file z
def numberRounds (z:Seed (p:=p) (A:=A) (k:=k) (S:=S)):ℕ:=z.1.R
abbrev Round:=Item (numberRounds (p:=p) (A:=A) (k:=k) (S:=S))
def fileRound (z:Round (p:=p) (A:=A) (k:=k) (S:=S)):Word:=key fileSeed z
def back (z:Round (p:=p) (A:=A) (k:=k) (S:=S)):Guess p A k S:=z.1.1
def height (z:Round (p:=p) (A:=A) (k:=k) (S:=S)):ℕ:=(back z).m
def value (z:Round (p:=p) (A:=A) (k:=k) (S:=S)) (j:Fin (height z)):ℕ:=
  Setting.symbol p A k S (back z).h (back z).r.budget z.1.2 z.2 j
def code (z:Round (p:=p) (A:=A) (k:=k) (S:=S)):ℕ:=Residues.valueN (back z).h.Q (back z).table (value z)
def transcript (u:Seed (p:=p) (A:=A) (k:=k) (S:=S)) (r:Fin u.1.R):Fin u.1.h.Q:=
  ⟨code ⟨u,r⟩,Nat.mod_lt _ u.1.h.prime_Q.pos⟩
variable (p A k S)
abbrev RF:=fileRound (p:=p) (A:=A) (k:=k) (S:=S)
abbrev SF:=fileSeed (p:=p) (A:=A) (k:=k) (S:=S)
theorem baseSeed:Computes (SF p A k S) (file∘Sigma.fst):=source file size
theorem baseRound:Computes (RF p A k S) (file∘back):=(source fileSeed numberRounds).then_ ((baseSeed p A k S).reindex Sigma.fst)
attribute [local irreducible] Setting.cap Universal.space
abbrev At:=Item (height (p:=p) (A:=A) (k:=k) (S:=S))
def top (v:At p A k S):=back v.1
def af (v:At p A k S):Word:=key (RF p A k S) v
theorem parent_:Computes (af p A k S) ((RF p A k S)∘Sigma.fst):=source (RF p A k S) height
theorem ctx_:Computes (af p A k S) (file∘top p A k S):=(parent_ p A k S).then_ ((baseRound p A k S).reindex Sigma.fst)
theorem rank_:N (af p A k S) (fun z=>z.1.2.val):=(parent_ p A k S).then_ ((ordinal (SF p A k S) numberRounds).reindex Sigma.fst)
theorem first_:N (af p A k S) (fun z=>(top p A k S z).h.s):=(ctx_ p A k S).then_ ((s_ p A k S).reindex (top p A k S))
theorem column_:N (af p A k S) (fun z=>Design.rowN (top p A k S z).h.s k z.1.2.val z.2.val):=by
  exact Design.row_file (src:=af p A k S) (fun z=>(top p A k S z).h.s) (fun z=>z.1.2.val) (fun z=>z.2.val) k
    (fun z=>(top p A k S z).h.prime_s.pos) (first_ p A k S) (rank_ p A k S) (ordinal (RF p A k S) height)
def addr (z:At p A k S):Fin ((top p A k S z).m*(top p A k S z).h.s):=
  Setting.index p A k S (top p A k S z).h (top p A k S z).r.budget z.1.2 z.2
theorem offset_:N (af p A k S) (fun z=>(addr p A k S z).val):=
  plus (column_ p A k S) (mul (first_ p A k S) (ordinal (RF p A k S) height))
theorem seedrank_:N (af p A k S) (fun z=>z.1.1.2.val):=(copy (af p A k S)).computes.first.first.second
theorem symbol_:N (af p A k S) (fun z=>value z.1 z.2):=by
  let g:=top p A k S
  have iq:N (af p A k S) (fun z=>(g z).h.Q):=(ctx_ p A k S).then_ ((q_ p A k S).reindex g)
  have cap:N (af p A k S) (fun z=>(g z).h.cap):=(ctx_ p A k S).then_ ((cap_ p A k S).reindex g)
  exact FieldTape.cell_file (s:=af p A k S) (fun z=>(g z).h.Q) (fun z=>(g z).m*(g z).h.s) (fun z=>(g z).h.cap)
    (fun z=>z.1.1.2) (addr p A k S) (fun z=>(g z).h.prime_Q.pos) (fun z=>(g z).r.budget.seed_room)
    iq cap (seedrank_ p A k S) (offset_ p A k S)
theorem code_:N (RF p A k S) code:=by
  let ctx:=baseRound p A k S
  exact Residues.value_file (s:=RF p A k S) height (fun z=>(back z).h.Q) (fun z=>(back z).table) value
    (fun z=>Setting.width_pos p A (back z).h) (fun z=>(back z).h.prime_Q.one_lt)
    (ctx.then_ ((width_ p A k S).reindex back)) (ctx.then_ ((q_ p A k S).reindex back))
    (ctx.then_ ((table_file p A k S).reindex back)) (symbol_ p A k S)
theorem fixed_field:Computes (RF p A k S) (fun z=>Code.field (bits (back z).h.Q) (code z)):=by
  have big (z:Round (p:=p) (A:=A) (k:=k) (S:=S)):code z<2^bits (back z).h.Q:=
    (Nat.mod_lt _ (back z).h.prime_Q.pos).trans (Nat.lt_log2_self (n:=(back z).h.Q))
  exact WilliamsTableau.Fields.unary big
    (FieldTape.binary_width (fun z=>(back z).h.prime_Q.pos) ((baseRound p A k S).then_ ((q_ p A k S).reindex back))) (code_ p A k S)
theorem challenge:Computes (SF p A k S) (fun z=>challengeFile (S:=S) (n:=z.1.n) (transcript z)):=
  Records.joined_ _ numberRounds (fun u r=>Code.field (bits u.1.h.Q) (code ⟨u,r⟩))
    ((baseSeed p A k S).then_ ((rounds_ p A k S).reindex Sigma.fst)) (fixed_field p A k S)
end Guess
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.Guess.challenge
