import Paper7.DegreeThreeBaseEdges

/-! Every actual tour in the literal base graph satisfies all directed
incidences of the twelve-vertex clause; no local routing is assumed. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

def clauseEmbedding (c:Fin m):Fin 12↪Vertex n m where
  toFun:=clause c
  inj':=by intro i j h;exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

theorem clause_out (t:(graph n m).Tour) (c:Fin m) (i:Fin 12) (last:i≠5):
    t.next (clause c i)=clause c (clauseNext 0 i) ∨
      ∃k:Fin 6,altSource k=i ∧ t.next (clause c i)=clause c (altTarget k):=by
  rcases outgoing t (clause c i) with h|⟨e,hs,hd⟩
  · exact .inl (h.trans (clause_at _ c i last))
  · rcases e with v|⟨d,k⟩
    · cases hs
    · have eq:=Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hs))
      rcases eq with ⟨rfl,eq⟩
      exact .inr ⟨k,eq,hd⟩

theorem clause_in (t:(graph n m).Tour) (c:Fin m) (u v:Fin 12) (last:u≠5)
    (base:clauseNext 0 u=v):
    t.next.symm (clause c v)=clause c u ∨
      ∃k:Fin 6,altTarget k=v ∧ t.next.symm (clause c v)=clause c (altSource k):=by
  have step:next (n:=n) (fun _=>0) (clause c u)=clause c v:=by
    rw [clause_at _ c u last,base]
  rcases incoming t (clause c u) (clause c v) step with h|⟨e,hs,hd⟩
  · exact .inl h
  · rcases e with x|⟨d,k⟩
    · cases hs
    · have eq:=Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hs))
      rcases eq with ⟨rfl,eq⟩
      exact .inr ⟨k,eq,hd⟩

theorem out_pair (t:(graph n m).Tour) (c:Fin m) (i a b:Fin 12) (last:i≠5)
    (main:clauseNext 0 i=a ∨ clauseNext 0 i=b)
    (alternatives:∀k,altSource k=i→altTarget k=a ∨ altTarget k=b):
    t.next (clause c i)=clause c a ∨ t.next (clause c i)=clause c b:=by
  rcases clause_out t c i last with h|⟨k,hs,hd⟩
  · exact main.elim (fun eq=>.inl (h.trans (congrArg (clause c) eq)))
      (fun eq=>.inr (h.trans (congrArg (clause c) eq)))
  · exact (alternatives k hs).elim (fun eq=>.inl (hd.trans (congrArg (clause c) eq)))
      (fun eq=>.inr (hd.trans (congrArg (clause c) eq)))

theorem in_pair (t:(graph n m).Tour) (c:Fin m) (u v a b:Fin 12) (last:u≠5)
    (base:clauseNext 0 u=v) (main:u=a ∨ u=b)
    (alternatives:∀k,altTarget k=v→altSource k=a ∨ altSource k=b):
    t.next.symm (clause c v)=clause c a ∨ t.next.symm (clause c v)=clause c b:=by
  rcases clause_in t c u v last base with h|⟨k,hs,hd⟩
  · exact main.elim (fun eq=>.inl (h.trans (congrArg (clause c) eq)))
      (fun eq=>.inr (h.trans (congrArg (clause c) eq)))
  · exact (alternatives k hs).elim (fun eq=>.inl (hd.trans (congrArg (clause c) eq)))
      (fun eq=>.inr (hd.trans (congrArg (clause c) eq)))

theorem local_edges (t:(graph n m).Tour) (c:Fin m):Clause.Local t.next (clauseEmbedding c) where
  out0:=out_pair t c 0 1 6 (by decide) (by decide) (by decide)
  out1:=(out_pair t c 1 2 2 (by decide) (by decide) (by decide)).elim id id
  out2:=out_pair t c 2 3 8 (by decide) (by decide) (by decide)
  out3:=(out_pair t c 3 4 4 (by decide) (by decide) (by decide)).elim id id
  out4:=out_pair t c 4 5 10 (by decide) (by decide) (by decide)
  out6:=(out_pair t c 6 11 11 (by decide) (by decide) (by decide)).elim id id
  out7:=out_pair t c 7 6 1 (by decide) (by decide) (by decide)
  out8:=(out_pair t c 8 7 7 (by decide) (by decide) (by decide)).elim id id
  out9:=out_pair t c 9 8 3 (by decide) (by decide) (by decide)
  out10:=(out_pair t c 10 9 9 (by decide) (by decide) (by decide)).elim id id
  out11:=out_pair t c 11 10 5 (by decide) (by decide) (by decide)
  in1:=in_pair t c 7 1 0 7 (by decide) (by decide) (by decide) (by decide)
  in3:=in_pair t c 2 3 2 9 (by decide) (by decide) (by decide) (by decide)
  in5:=in_pair t c 4 5 4 11 (by decide) (by decide) (by decide) (by decide)

theorem literal_pattern (t:(graph n m).Tour) (c:Fin m):
    ∃j:Fin 3,Clause.pattern t.next (clauseEmbedding c) j:=by
  apply Clause.exactly_one t.next t.spanning _ (clauseEmbedding c) (local_edges t c)
  have h:=Fintype.card_le_of_injective _ (clauseEmbedding (n:=n) c).injective
  have card:Fintype.card (Fin 12)=12:=Fintype.card_fin _
  omega

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.literal_pattern
