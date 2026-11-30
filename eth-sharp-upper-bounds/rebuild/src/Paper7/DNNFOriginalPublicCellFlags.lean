import Paper7.DNNFOriginalPublicCellKernels

namespace Paper7.WordSimulation.MultiTape.Flat.Relative
open Interpreter

theorem occupied (c : Block (Fin n) (Fin o)) (pins : Fin n→ℕ) (base : ℕ) :
    Above base (instantiated c pins base) := by
  intro r h
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
  have lo:=above c v hv
  change base≤addresses pins base v.dst
  simp [addresses,Nat.not_lt.mpr lo]

end Paper7.WordSimulation.MultiTape.Flat.Relative
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def inputs (m : ℤ→Bool) (x y c d : ℕ) : PairPort a→Bool
  | .inl .present=>m c | .inr .present=>m d
  | .inl (.bit j)=>m (x+j.val:ℕ) | .inr (.bit j)=>m (y+j.val:ℕ)

def keys (c d t : ℕ) : Fin 4→ℕ:=![c,d,t,t+3]
def flagBase (t : ℕ):=t+6
def flagAt (t : ℕ) (i : Fin 3):=flagBase t+flags.gates+i.val
def startDigits (t : ℕ):=flagBase t+flags.gates+3
def header (x y c d t a : ℕ):=comparisons x y t a++Flat.Relative.instantiated flags (keys c d t) (flagBase t)

theorem header_value (m : ℤ→Bool) (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    let M:=rows 0 m (header x y c d t a)
    let v:=inputs (a := a) m x y c d
    let f:=flags.run (flagInput v ((rawLess a false).run v ()) ((rawLess a true).run v ()))
    (∀j,M (flagAt t j)=f j) ∧ ∀i : ℕ,i<t→M i=m i := by
  let v:=inputs (a := a) m x y c d
  let b:=flagBase t
  let fs:=Flat.Relative.instantiated flags (keys c d t) b
  let M:=rows 0 m (comparisons x y t a)
  have fit (i : Fin 4) : keys c d t i<b:=by fin_cases i <;> simp [keys,b,flagBase] <;> omega
  obtain ⟨lt,gt,stay⟩:=compare_pair m x y t a hx hy v (fun _=>rfl) (fun _=>rfl)
  have find_ : (fun i=>M (keys c d t i))=flagInput v ((rawLess a false).run v ()) ((rawLess a true).run v ()):=by
    funext j
    fin_cases j
    · exact stay c hc
    · exact stay d hd
    · exact lt
    · exact gt
  have all:=Flat.Relative.output flags (keys c d t) b fit M
  rw [find_] at all
  dsimp only
  rw [header,Flat.rows_append]
  refine ⟨all,fun i hi=>?_⟩
  exact (Flat.unchanged M b fs (Flat.Relative.occupied flags _ _) i (by dsimp [b,flagBase];omega)).trans (stay _ hi)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.header_value
