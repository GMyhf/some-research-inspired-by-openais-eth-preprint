import Paper7.WordMemoryPublicSwapValues
import Paper7.WordMemoryPublicSortMeaning

/-! The serialized public schedule determines the complete chronological
list of original sorting-gate witnesses on arbitrary input words. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open GateClauses

def gatesAt : Event → (ℕ → Fin (2^w)) → List Bool
  | .reverse ..,_=>[]
  | .exchange a b,x=>pairValues (x a) (x b)
def witness : List Event → (ℕ → Fin (2^w)) → List Bool
  | [],_=>[]
  | e::es,x=>gatesAt e x++witness es (e.apply x)

theorem witness_append (a b : List Event) (x : ℕ → Fin (2^w)):
    witness (a++b) x=witness a x++witness b (execute a x):=by
  induction a generalizing x with
  | nil=>rfl
  | cons e es ih=>
    change gatesAt e x++witness (es++b) (e.apply x)=_
    rw [ih,←List.append_assoc];rfl

theorem cross_witness (b h n : ℕ) (fit:n ≤ h) (x : ℕ → Fin (2^w)):
    witness (partialCross b h n) x=(List.range n).flatMap (fun j=>pairValues (x (b+j)) (x (b+h+j))):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let old:=execute (partialCross b h n) x
    obtain ⟨_,kept⟩:=pair_values b h n (by omega) x
    have lo:old (b+n)=x (b+n):=kept _ (Or.inr le_rfl) (Or.inl (by omega))
    have hi:old (b+h+n)=x (b+h+n):=kept _ (Or.inr (by omega)) (Or.inr le_rfl)
    rw [partialCross,List.range_succ,List.map_append,witness_append,List.flatMap_append]
    change witness (partialCross b h n) x++(pairValues (old (b+n)) (old (b+h+n))++[])=_
    rw [ih (by omega),lo,hi];rfl

theorem original_witness {k : ℕ} (N : Net k) (base : ℕ) (p x : ℕ → Fin (2^w))
    (source:∀i<slots k,x (base+i)=p i):
    GateClauses.values (N.block w) (stimulus k w p)=witness (trace N base) x:=by
  induction N generalizing base p x with
  | id | reverseRight=>rfl
  | seq a b ha hb=>
    rw [Net.block,GateClauses.values,Net.block_correct,trace,witness_append,ha base p x source,
      hb base (a.run p) (execute (trace a base) x) (interpreted a base p x source).1]
  | @half k a b ha hb=>
    let h:=slots k
    have left_src (i : ℕ) (hi:i<h):x (base+i)=p i:=source i (by change i<h+h;omega)
    have kept:=(interpreted a base p x left_src).2
    have right_src (i : ℕ) (hi:i<h):execute (trace a base) x (base+h+i)=p (i+h):=by
      rw [kept _ (Or.inr (by change base+h ≤ _;omega)),show base+h+i=base+(i+h) by omega]
      exact source _ (by change i+h<h+h;omega)
    rw [Net.block,values_project,GateClauses.values,values_reindex,values_reindex,trace,witness_append]
    exact congrArg₂ List.append (ha base p x left_src) (hb (base+h) (fun i=>p (i+h)) _ right_src)
  | @cross k=>
    let h:=slots k
    rw [Net.block,values_project,bank_values,trace]
    change (List.ofFn _).flatten=witness (partialCross base h h) x
    rw [cross_witness base h h le_rfl,List.flatMap_def]
    congr 1;apply List.ext_getElem
    · simp [h]
    · intro i left_ right_
      have hi:i<h:=by simpa [h] using left_
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,swap_values,pairValues]
      have lo:=source i (by change i<h+h;omega)
      have high:=source (i+h) (by change i+h<h+h;omega)
      rw [lo,show base+h+i=base+(i+h) by omega,high];rfl

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.original_witness
