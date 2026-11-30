import Paper7.CircuitBlocksD2DegreeSweep

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeGraphCounter NativePhysicalSlots.Stream NativeDfsNetwork.BareGraph
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation

def above (base count keys threshold:Term k):Rel k:=
  .ex keys (.ex (count.up.plus (.constant 1)) (.and (below threshold.up.up index)
    (.read (lookup (block base.up.up count.up.up index.up) count.up.up index))))
theorem beyond (base n keys t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ)
    (board:Table (base.eval v) (n.eval v) (keys.eval v) f m) (fits:∀c<keys.eval v,f c≤n.eval v):
    (above base n keys t).holds v m ((block base n keys).eval v) ↔ ∃c<keys.eval v,t.eval v<f c:=by
  let V:=keys.eval v;let E:=n.eval v;let B:=base.eval v;let z:=fun c r=>extend (extend v c) r
  have at_ (c r:ℕ):(lookup (block base.up.up n.up.up index.up) n.up.up index).eval (z c r)=address (slot B E c) E r:=by
    simp only [z,location,at_block,Term.lifted,index_value,B,E]
  have in_ (c r:ℕ) (hc:c<V) (hr:r≤E):address (slot B E c) E r<(block base n keys).eval v:=by
    have small:=inside (slot B E c) E r hr
    have blocks:=Nat.mul_le_mul_left (width E) (Nat.succ_le_of_lt hc)
    rw [Nat.mul_succ] at blocks;rw [at_block];change _<slot B E V;unfold slot at *;omega
  change (∃c<V,∃r<(n.up.plus (.constant 1)).eval (extend v c),
      (below t.up.up index).holds (z c r) m ((block base n keys).eval v) ∧
      ((lookup (block base.up.up n.up.up index.up) n.up.up index).eval (z c r)<(block base n keys).eval v ∧
      m ((lookup (block base.up.up n.up.up index.up) n.up.up index).eval (z c r))=true))↔_
  have bound (c:ℕ):(n.up.plus (.constant 1)).eval (extend v c)=E+1:=by change n.up.eval _+1=E+1;rw [Term.lifted]
  have test (c r:ℕ):(below t.up.up index).holds (z c r) m ((block base n keys).eval v)↔t.eval v<r:=by
    simp only [below_iff,z,Term.lifted,index_value]
  simp only [bound,test,at_]
  constructor
  · rintro ⟨c,hc,r,hr,lo,_,flag⟩;have eq:r=f c:=by rw [board c hc r (by omega),decide_eq_true_eq] at flag;exact flag
    exact ⟨c,hc,eq ▸ lo⟩
  · rintro ⟨c,hc,gt⟩;have val:=fits c hc;exact ⟨c,hc,f c,by omega,gt,in_ c (f c) hc val,
      (board _ hc _ val).trans (decide_eq_true rfl)⟩

def actualPeak (g:Data):=max (peak g.x) (peak g.y)
theorem exceeds (g:Data) (j:ℕ): (∃i<g.V+g.H,j<score g i) ↔ j<actualPeak g:=by
  simp only [actualPeak,lt_max_iff,peak,Finset.lt_sup_iff,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,yes⟩;by_cases l:i<g.V
    · exact Or.inl ⟨⟨i,l⟩,by simpa only [score,if_pos l] using yes⟩
    · exact Or.inr ⟨⟨i-g.V,by omega⟩,by simpa only [score,if_neg l] using yes⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨i.val,by have:=i.isLt;omega,by rw [score,if_pos i.isLt];exact h⟩
    · exact ⟨g.V+i.val,by have:=i.isLt;omega,by rw [score,if_neg (by omega),Nat.add_sub_cancel_left];exact h⟩

def exactDegree (b n keys i:Term k):Rel k:=
  .and (.not (below i (.constant 1))) (.and (.not (above b n keys i))
    (.or (.pure_ (.eq i (.constant 1))) (above b n keys (i.minus (.constant 1)))))
theorem unique (b n keys i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g:Data)
    (nf:n.eval v=g.E) (all_:keys.eval v=g.V+g.H) (stored:Table (b.eval v) g.E (g.V+g.H) (score g) m):
    (exactDegree b n keys i).holds v m ((block b n keys).eval v)↔i.eval v=degree g:=by
  have board:Table (b.eval v) (n.eval v) (keys.eval v) (score g) m:=by rw [nf,all_];exact stored
  have fits (c:ℕ) (_:c<keys.eval v):score g c≤n.eval v:=nf ▸ score_bound g c
  have hi (j:Term k):(above b n keys j).holds v m ((block b n keys).eval v)↔j.eval v<actualPeak g:=by
    rw [beyond b n keys j v m (score g) board fits,all_,exceeds]
  change (¬(below i (.constant 1)).holds v m _ ) ∧ (¬(above b n keys i).holds v m _) ∧
    (i.eval v=1 ∨ (above b n keys (i.minus (.constant 1))).holds v m _)↔_
  rw [below_iff,hi,hi]
  change (¬i.eval v<1) ∧ (¬i.eval v<actualPeak g) ∧ (i.eval v=1 ∨ i.eval v-1<actualPeak g) ↔ i.eval v=max 1 (actualPeak g)
  omega
end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.unique
