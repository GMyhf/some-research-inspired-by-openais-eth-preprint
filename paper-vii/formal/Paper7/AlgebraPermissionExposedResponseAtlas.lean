import Paper7.AlgebraPermissionExposedResponseTokens
import Paper7.PermissionBareVacancyLookup
import Paper7.AlgebraPermissionExposedReplySlice

/-! The complete prefix-rank table of the actual return delimiters is
generated in RAM from raw bits. A data bit of value false still has
a true occupation tag. -/
namespace Paper7.PermissionExposedResponseAtlas
open PermissionExposedPairStream PermissionExposedResponseTokens PermissionBareVacancyLookup
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueSlices
  NativeBinary
def addr (a i:Term d):=a.plus ((Term.constant 2).times i)
def data (a i:Term d):=(addr a i).plus (.constant 1)
theorem tag_at (a i:Term d) (v:Fin d→ℕ):(addr a i).eval v=a.eval v+2*i.eval v:=by
  simp only [addr,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem data_at (a i:Term d) (v:Fin d→ℕ):(data a i).eval v=a.eval v+2*i.eval v+1:=by
  change (addr a i).eval v+1=_;rw [tag_at]
def Raw (a n:ℕ) (ps:List Pair_) (m:ℤ→Bool):Prop:=
  ∀i<n,m (a+2*i:ℕ)=(at_ ps i).1 ∧ m (a+2*i+1:ℕ)=(at_ ps i).2
theorem original (pre:List Bool) (ps:List Pair_) (N:ℕ):Raw pre.length N ps (memory (pre++raw ps)):=by
  intro j _
  rw [show pre.length+2*j+1=pre.length+(2*j+1) by omega,suffix_memory,suffix_memory]
  exact pair_ ps j
def flags (src n b:Term d):Family d:=
  mapTemplate n (addr src.up (index d)) (addr src.up (index d)) b (fun x _=>!x)
def program (src n b:Term d):Family d:=.seq (flags src n b) (PermissionBarePrefixMachine.grid b n)
def top (b n:Term d):=(PermissionBarePrefixMachine.gridA b n).plus ((n.plus (.constant 1)).times (n.plus (.constant 1)))
theorem top_at (b n:Term d) (v:Fin d→ℕ):(top b n).eval v=finish (b.eval v) (n.eval v):=by
  change (PermissionBarePrefixMachine.gridA b n).eval v+((n.plus (.constant 1)).times (n.plus (.constant 1))).eval v=_
  rw [Term.times_value];rfl

theorem built (src n b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (ps:List Pair_)
    (input:Raw (src.eval v) (n.eval v) ps m) (lo:src.eval v+2*n.eval v≤b.eval v):
    let s:=rows 0 m ((program src n b).rows v)
    agree (b.eval v) s m ∧ Raw (src.eval v) (n.eval v) ps s ∧ Table (b.eval v) (n.eval v) s (stop_ ps):=by
  let mid:=rows 0 m ((flags src n b).rows v)
  let f:=fun i:ℕ=>(addr src.up (index d)).eval (extend v i)
  have ev (i:ℕ):f i=src.eval v+2*i:=by rw [show f i=(addr src.up (index d)).eval (extend v i) from rfl,tag_at,Term.lifted,PermissionExposedReplySlice.index_eval]
  have safe (i:ℕ) (h:i<n.eval v):f i<b.eval v ∨ b.eval v+n.eval v≤f i:=by left;rw [ev];omega
  have saved:agree (b.eval v) mid m:=by
    intro i hi;change rows 0 m ((mapTemplate n _ _ b _).rows v) i=_
    rw [map_template];exact map_outside _ f f _ _ _ _ (.inl hi)
  have flags_ (i:ℕ) (hi:i<n.eval v):mid (b.eval v+i:ℕ)=stop_ ps i:=by
    have window:view mid (b.eval v) (n.eval v)=List.ofFn (fun i:Fin (n.eval v)=> !(m (f i.val))):=by
      change view (rows 0 m ((mapTemplate n _ _ b _).rows v)) _ _=_
      rw [map_template,map_disjoint _ f f _ _ _ safe safe]
    have sample:=view_field mid (b.eval v) _ _ window ⟨i,hi⟩
    rw [ev,input i hi |>.1] at sample
    exact sample
  obtain ⟨keep,ranks⟩:=PermissionBarePrefixMachine.generated b n v mid (stop_ ps) flags_
  let S:=rows 0 mid ((PermissionBarePrefixMachine.grid b n).rows v)
  have below:agree (b.eval v+n.eval v) S mid:=keep
  have low:agree (b.eval v) S m:=fun i hi=>(below i (by omega)).trans (saved i hi)
  dsimp only;rw [program,Family.rows,rows_append]
  refine ⟨low,?_,?_,ranks⟩
  · intro i hi;exact ⟨(low _ (by omega)).trans (input i hi).1,(low _ (by omega)).trans (input i hi).2⟩
  · intro i hi;exact (below _ (by omega)).trans (flags_ i hi)

#print axioms built
end Paper7.PermissionExposedResponseAtlas
