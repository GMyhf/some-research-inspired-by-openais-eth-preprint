import Paper7.DNNFOriginalPublicPointerFile

/-! Decode the actually printed pointer-distance records. Every source
position, side and requested binary address bit agrees with the child
routing callback of the original normalized geometry. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
open OrdinarySource BitRows BitStream WordSimulation WordSimulation.MultiTape

def decode : ℕ→List Letter→List Link
  | _,[]=>[]
  | d,.tick::xs=>decode (d+1) xs
  | _,.atom::xs=>⟨none,none⟩::decode 0 xs
  | _,.unary::xs=>⟨some 1,some 1⟩::decode 0 xs
  | d,.binary::xs=>⟨some d,some 1⟩::decode 0 xs
  | d,_::xs=>decode d xs

theorem ticks_decoder (d n : ℕ) (xs : List Letter) :
    decode d (List.replicate n .tick++xs)=decode (d+n) xs := by
  induction n generalizing d with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ,List.cons_append,decode,ih]
    congr 1;omega

theorem decodes (t : Layout) (tail : List Letter) :
    decode 0 (program t++tail)=offsets t++decode 0 tail := by
  induction t generalizing tail with
  | leaf=>rfl
  | one t ih=>simp [program,List.append_assoc,ih,decode,offsets]
  | two l r hl hr=>simp [program,List.append_assoc,hl,hr,ticks_decoder,decode,offsets]

theorem index_bit {a w : ℕ} (t : Layout) (i : Fin t.count) (side : Bool) (j : Fin (addressWidth t.count)) :
    let rows:=decode 0 (program t)
    let row:=rows[i.val]?
    (row.bind (fun x=>getSide x side)).elim false (fun off=>(i.val-off).testBit j.val)=
      (addressInfo t (a := a) (w := w) (.child i side j)).elim (fun _=>false) id := by
  have all_ : decode 0 (program t)=offsets t:=by simpa [decode] using decodes t []
  dsimp only
  rw [all_,List.getElem?_eq_getElem ((offsets_length t).symm ▸ i.isLt)]
  simp only [Option.bind_some,indexed t i.val i.isLt]
  rfl

def tape (t : Layout) (z : ℤ) : Letter :=
  (Streaming.sym .atom (encoded t) z |> digit)

theorem true_file (t : Layout) :
    let src:=tape t
    let final_:=run (Cursors.machine driver) (Cursors.frame driver (inputs src) (state .main 0 0 0 [])) (work t)
    final_.head 0=t.count ∧ final_.head 1=0 ∧ final_.head 2=0 ∧ final_.head 3=(program t).length ∧
      (∀j : Fin (program t).length,∀k,final_.tape 3 j.val k=alpha.put ((program t).get j) k) ∧
      work t≤t.count*(3*t.count+3) := by
  have loaded : Loaded (tape t) 0 (encoded t):=by
    intro j
    have hz : ¬ (j.val:ℤ)<0:=by omega
    simp [tape,Streaming.sym,hz]
  have actual:=all_records (tape t) t 0 [] loaded
  change MultiTape.run _ _ _=_ at actual
  dsimp only
  rw [actual]
  refine ⟨?_,rfl,rfl,?_,?_,cost t⟩
  · change 0+(t.count:ℤ)=_;omega
  · change (([]++program t).length:ℤ)=_;simp
  · intro j k
    change alpha.put (Streaming.sym .other ([]++program t) j.val) k=_
    have eq : Streaming.sym .other (program t) (j.val:ℤ)=(program t).get j:=by simp [Streaming.sym]
    rw [List.nil_append,eq]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.index_bit
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.true_file
