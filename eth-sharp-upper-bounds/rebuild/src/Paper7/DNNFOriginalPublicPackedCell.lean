import Paper7.DNNFOriginalPublicCellPrice
import Paper7.WordMultiTapeScatter

/-! The two results of a sparse cell are exported as two consecutive
presence-plus-digits words in a fresh region, suitable for reuse as the
inputs to the next cell of a sorting bank. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter Hardware

def index : PairPort a→ℕ
  | .inl .present=>0 | .inl (.bit j)=>j.val+1
  | .inr .present=>a+1 | .inr (.bit j)=>a+2+j.val

def address (t : ℕ) (p : PairPort a):=maxAddress t a+index p

theorem distinct (p q : PairPort a) (eq : index p=index q) : p=q := by
  rcases p with (_|i)|(_|i) <;> rcases q with (_|j)|(_|j) <;> simp_all [index,Fin.ext_iff] <;> omega

def flagMoves (t a : ℕ) : List Flat.Scatter.Move:=
  [(flagAt t 2,maxAddress t a),(flagAt t 1,maxAddress t a+(a+1))]
def digitMoves (t a i : ℕ) : List Flat.Scatter.Move:=
  [(payloadAt (startDigits t) i 0,maxAddress t a+(i+1)),(payloadAt (startDigits t) i 1,maxAddress t a+(a+2+i))]
def moves (t a : ℕ):=flagMoves t a++(List.range a).flatMap (digitMoves t a)

theorem origins (t a : ℕ) (z : Flat.Scatter.Move) (hz : z∈moves t a) : ∃p : PairPort a,z=(result t p,address t p) := by
  rcases List.mem_append.mp hz with flag|digit
  · simp only [flagMoves,List.mem_cons,List.not_mem_nil,or_false] at flag
    rcases flag with rfl|rfl
    · exact ⟨.inl .present,rfl⟩
    · exact ⟨.inr .present,rfl⟩
  · obtain ⟨j,hj,hit⟩:=List.mem_flatMap.mp digit
    let i:Fin a:=⟨j,List.mem_range.mp hj⟩
    simp only [digitMoves,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact ⟨.inl (.bit i),rfl⟩
    · exact ⟨.inr (.bit i),rfl⟩

theorem required (t : ℕ) (p : PairPort a) : (result t p,address t p)∈moves t a := by
  rcases p with (_|j)|(_|j)
  · exact List.mem_append_left _ List.mem_cons_self
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,List.mem_cons_self⟩
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem src_below (t : ℕ) (p : PairPort a) : result t p<maxAddress t a := by
  have low (j : Fin 3) : flagAt t j<maxAddress t a:=by dsimp [flagAt,maxAddress,arena,startDigits];omega
  rcases p with (_|j)|(_|j)
  · exact low 2
  · exact payload_before (startDigits t) a j.val j.isLt 0
  · exact low 1
  · exact payload_before (startDigits t) a j.val j.isLt 1

def body_ (x y c d t a : ℕ):=body x y c d t a++Flat.Scatter.program (moves t a)

theorem packed_bits (m : ℤ→Bool) (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    (fun p : PairPort a=>rows 0 m (body_ x y c d t a) (address t p))=(splitBlock a).run (inputs m x y c d) := by
  let M:=rows 0 m (body x y c d t a)
  let ps:=moves t a
  have low (r : Flat.Scatter.Move) (hr : r∈ps) : r.1<maxAddress t a:=by obtain ⟨p,rfl⟩:=origins t a r hr;exact src_below t p
  have high (r : Flat.Scatter.Move) (hr : r∈ps) : maxAddress t a≤r.2:=by obtain ⟨p,rfl⟩:=origins t a r hr;exact Nat.le_add_right _ _
  have same (r : Flat.Scatter.Move) (hr : r∈ps) (s : Flat.Scatter.Move) (hs : s∈ps) (eq : r.2=s.2) : r.1=s.1:=by
    obtain ⟨p,rfl⟩:=origins t a r hr
    obtain ⟨q,rfl⟩:=origins t a s hs
    exact congrArg (result t) (distinct p q (Nat.add_left_cancel eq))
  have copy:=Flat.Scatter.recovered M ps (maxAddress t a) low high same
  have cell:=all_ports m x y c d t a hx hy hc hd
  funext p
  rw [body_,Flat.rows_append]
  exact (copy _ (required t p)).trans (congrFun cell p)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.packed_bits
