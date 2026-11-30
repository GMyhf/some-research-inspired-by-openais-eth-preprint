import Paper7.DNNFOriginalProjectionHeader
import Paper7.NativeBinaryMemory
import Paper7.NativeBinaryCompareTemplate

/-! The comparison operands occur inside one original sparse file. The
final cardinality bit is separate from the legal name's a low bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
open OrdinaryFile BitStream NativeBinary

def a (p : Parameters):=addressWidth (p.visible+p.hidden)
def leading (p : Parameters) := unary (a p) (unary (addressWidth p.visible) (unary p.width (low (a p+1) (p.visible+p.hidden) [])))
def named (p : Parameters) (left : Tape) (x : ℕ) (right : Tape):=put p (left++low (a p) x right)

theorem append (p : Parameters) (xs ys : Tape) : put p xs++ys=put p (xs++ys):=by
  simp only [put,Writer.unary_append,←Writer.digits_low,List.append_assoc,List.cons_append]

theorem cutoff (p : Parameters) (tail : Tape):
    put p tail=leading p++low (a p+1) p.visible []++(p.prune::tail):=by
  simp only [put,leading,a,Writer.unary_append,←Writer.digits_low,List.append_assoc,List.nil_append]

theorem name_field (p : Parameters) (left : Tape) (x : ℕ) (right : Tape):
    named p left x right=put p left++low (a p) x []++right:=by
  rw [named,List.append_assoc,append];simp only [←Writer.digits_low,List.append_assoc,List.nil_append]

theorem middle (left word right : Tape) :
    NativeBinary.view (memory (left++word++right)) left.length word.length=word:=by
  have inside_:=memory_view (left++word++right)
  have first_:=(view_split _ 0 (left++word) right inside_).1
  simpa only [Nat.zero_add] using (view_split _ 0 left word first_).2

theorem last_digit (q y : ℕ) : low (q+1) y []=low q (y%2^q) []++[y.testBit q]:=by
  rw [low_mod,low_digits,low_digits,List.ofFn_succ_last];rfl

theorem fields (p : Parameters) (left : Tape) (x : ℕ) (right : Tape):
    let xs:=named p left x right
    let m:=memory xs
    let q:=a p
    let u:=(put p left).length
    let k:=(leading p).length
    u+q≤xs.length ∧ k+q<xs.length ∧ NativeBinary.view m u q=low q x [] ∧
      NativeBinary.view m k q=low q (p.visible%2^q) [] ∧ m ((k+q:ℕ):ℤ)=p.visible.testBit q:=by
  let xs:=named p left x right
  let q:=a p
  let lo:=(put p left).length
  let k:=(leading p).length
  let m:=memory xs
  have a1:xs=put p left++low q x []++right:=name_field ..
  have a2:xs=leading p++low (q+1) p.visible []++(p.prune::(left++low q x right)):=cutoff ..
  have l1:lo+q≤xs.length:=by rw [a1];simp [lo,low_length]
  have l2:k+q<xs.length:=by rw [a2];simp only [List.length_append,low_length,List.length_nil,List.length_cons,Nat.add_zero];dsimp [k];omega
  have first_:NativeBinary.view m lo q=low q x []:=by
    have z:=middle (put p left) (low q x []) right
    simpa only [←a1,m,lo,low_length,List.length_nil,Nat.add_zero] using z
  have second_:NativeBinary.view m k (q+1)=low (q+1) p.visible []:=by
    have z:=middle (leading p) (low (q+1) p.visible []) (p.prune::(left++low q x right))
    simpa only [←a2,m,k,low_length,List.length_nil,Nat.add_zero] using z
  rw [last_digit] at second_
  have closed:=view_split m k (low q (p.visible%2^q) []) [p.visible.testBit q] (by simpa [low_length] using second_)
  simp only [low_length,List.length_nil,Nat.add_zero,List.length_cons,Nat.zero_add] at closed
  exact ⟨l1,l2,first_,closed.1,List.cons.inj closed.2 |>.1⟩

theorem unsigned (q x c : ℕ) (hx:x<2^q) (hc:c≤2^q) :
    (decide (x<c%2^q)||c.testBit q)=decide (x<c):=by
  by_cases h:c<2^q
  · rw [Nat.mod_eq_of_lt h,Nat.testBit_lt_two_pow h,Bool.or_false]
  · have same:c=2^q:=by omega
    rw [same];simp [hx]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader.fields
